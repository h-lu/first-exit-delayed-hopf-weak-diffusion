module

public import HopfSolutions.Proof.CommonExponent

/-! Exponential integrability along both legs, including the long part of a tilted path. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Contour


variable {a : Data} {b e η A α γ ω l : ℝ} {z : ℂ}

def runSpeed (a : Data) := Real.sqrt ((2*a.B)^2/a.c)

lemma runSpeed_pos (ha : a.Valid) : 0 < runSpeed a :=
  Real.sqrt_pos.mpr (by have := ha.B_pos; have := ha.c_pos; positivity)

lemma rate_bound (ha : a.Valid) (he : 0 < η) (hb : Opening a η b)
    (hz : z ∈ wedge a b e) (h : Tilt a α γ) (hv : V ω z = α*U a ω z + γ) :
    rate α γ (U a ω z) ≤ runSpeed a * η := by
  have hs := runSpeed_pos ha
  rcases le_total (rate α γ (U a ω z)) 0 with h₀|h₀
  · exact h₀.trans (mul_pos hs he).le
  have hp := (le_add_of_nonneg_right
    (mul_nonneg (loss_pos ha).le (sq_nonneg _))).trans
    ((gain_loss ha h hv h₀).trans (hb.phase ha he hz))
  have hc := ha.c_pos
  have hq := h.normal ha
  have hi : rate α γ (U a ω z)^2 / 2 ≤ peak a ω z α γ :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith [sq_nonneg α])
  apply le_of_sq_le_sq _ (mul_pos hs he).le
  rw [mul_pow,runSpeed,Real.sq_sqrt (by positivity)]
  have hx := hi.trans hp
  field_simp at hx ⊢
  linarith only [hx]

def legTime (a : Data) (A : ℝ) := 2 * (runSpeed a+2*A+1) / (1-a.q^2)
def legCost (a : Data) (A : ℝ) := A^2/(4*dropRate a)+legTime a A

lemma legCost_pos (ha : a.Valid) (hA : 0 ≤ A) : 0 < legCost a A := by
  have := q_margin ha
  have := runSpeed_pos ha
  have := dropRate_pos ha
  unfold legCost legTime
  positivity

lemma long_step (ha : a.Valid) (he : η ∈ Ioc 0 1) (hA : 0 ≤ A)
    (hb : Opening a η b) (hz : z ∈ wedge a b e)
    (h : Tilt a α γ) (hv : V ω z = α*U a ω z + γ)
    (hl : 0 ≤ l) (hs : legTime a A*η ≤ l) :
    (G a ω z-G a ω (back z α l))/eps η +
      (exponent a η b A (back z α l) - exponent a η b A z) ≤ -l/η := by
  have hη := he.1
  rw [legTime,div_mul_eq_mul_div,div_le_iff₀ (q_margin ha)] at hs
  have ht : rate α γ (U a ω z-l/2) ≤ -(2*A+1)*η := by
    have hu := rate_bound ha hη hb hz h hv
    unfold rate at *
    linarith only [hu,hs,mul_le_mul_of_nonneg_right h.margin hl]
  have hα : |α| ≤ a.q := by rw [abs_of_nonneg h.lo]; exact h.hi
  rw [gain hv]
  refine (add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right ht hl) (eps_pos hη).le) (exp_step ha hA hα hl z η b)).trans ?_
  unfold eps
  field_simp
  have hp : η^3 ≤ η := pow_le_of_le_one hη.le he.2 (by decide)
  have hu : η^2 ≤ η := by nlinarith [he.2]
  nlinarith only [mul_le_mul_of_nonneg_left hp hl,
    mul_le_mul_of_nonneg_left hu (mul_nonneg hA hl),mul_nonneg hA hl,hl,he.2,hη]

lemma leg_bound (ha : a.Valid) (he : η ∈ Ioc 0 1) (hA : 0 ≤ A)
    (hb : Opening a η b) (hz : z ∈ wedge a b e)
    (h : Tilt a α γ) (hv : V ω z = α*U a ω z + γ) (hl : 0 ≤ l) :
    (G a ω z-G a ω (back z α l))/eps η +
      (exponent a η b A (back z α l) - exponent a η b A z) ≤ legCost a A - l/η := by
  rcases le_total l (legTime a A*η) with hs|hs
  · apply (weighted_gain ha he.1 hA h hv hl b).trans
    unfold legCost
    linarith [(div_le_iff₀ he.1).mpr hs]
  · apply (long_step ha he hA hb hz h hv hl hs).trans
    rw [neg_div]
    linarith [legCost_pos ha hA]

lemma entry_bound (ha : a.Valid) (he : 0 < η) (hb : Apex a b)
    (hz : z ∈ wedge a b e) (hx : z.re ≤ -1)
    (hα : |α| ≤ ell a b) (ho : ω ≤ 1) (hl : 0 ≤ l)
    (hA : 0 ≤ A) (hs : 2*A*η^2 ≤ 1/4) :
    (G a ω z-G a ω (back z α l))/eps η +
      (exponent a η b A (back z α l) - exponent a η b A z) ≤ -(l/4)/eps η := by
  have ht : |α| ≤ a.q := hα.trans (by linarith [hb.slope,ha.p_pos,ha.p_lt_q])
  refine (add_le_add (div_le_div_of_nonneg_right (entry_gain ha hb hz hx hα ho hl)
    (eps_pos he).le) (exp_step ha hA ht hl z η b)).trans ?_
  unfold eps
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hs hl]

end Contour
end DelayedHopf
