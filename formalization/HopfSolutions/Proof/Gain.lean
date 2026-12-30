module

public import HopfSolutions.Proof.Secant

/-! At the maximizing displacement the remaining common exponent controls the full detuning error. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Contour


variable {a : Data} {α γ ω : ℝ} {z : ℂ}

def margin (a : Data) := min a.p (a.q-a.p)

lemma margin_pos (ha : a.Valid) : 0 < margin a :=
  lt_min ha.p_pos (sub_pos.mpr ha.p_lt_q)

lemma margin_le (a : Data) : margin a ≤ a.p := min_le_left ..

lemma at_rest (ha : a.Valid) (h : Tilt a α γ) (hv : V ω z = α*U a ω z + γ)
    (hr : rate α γ (U a ω z) = 0) :
    margin a * |a.c*ω - nu a z| ≤ r a z := by
  have he : U a ω z = α*V ω z := by
    rw [hv]; unfold rate at hr; linarith
  have hd : (1-α^2)*V ω z = γ := by rw [he] at hv; linarith
  have hu : margin a * |V ω z| ≤ U a ω z - a.p * V ω z := by
    rw [he]
    rcases lt_trichotomy (V ω z) 0 with ht|ht|ht
    · have hg : γ < 0 := hd ▸ mul_neg_of_pos_of_neg (h.normal ha) ht
      rw [h.lower hg,abs_of_neg ht]
      linarith only [mul_le_mul_of_nonpos_right (margin_le a) ht.le]
    · simp [ht]
    · have hg : 0 < γ := hd ▸ mul_pos (h.normal ha) ht
      rw [h.upper hg,abs_of_pos ht]
      linarith only [mul_le_mul_of_nonneg_right
        (show margin a ≤ a.q-a.p from min_le_right ..) ht.le]
  have ht : |(1-a.p*α)*V ω z| ≤ |V ω z| := by
    rw [abs_mul,abs_of_pos (h.speed ha le_rfl)]
    exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (mul_nonneg ha.p_pos.le h.lo))
  have hi : a.c*ω - nu a z = (1-a.p*α)*V ω z - (|z.im|-z.im) := by
    rw [show (1-a.p*α)*V ω z = V ω z - a.p*U a ω z by rw [he]; ring]
    unfold U V Data.c nu
    ring
  have hy := sub_nonneg.mpr (le_abs_self z.im)
  have hx : |a.c*ω - nu a z| ≤ |V ω z| + (|z.im|-z.im) := by
    rw [hi,sub_eq_add_neg]
    apply (abs_add_le _ _).trans
    rw [abs_neg,abs_of_nonneg hy]
    exact add_le_add_left ht _
  apply (mul_le_mul_of_nonneg_left hx (margin_pos ha).le).trans
  have hz : r a z = U a ω z - a.p * V ω z + a.p*(|z.im|-z.im) := by
    unfold U V r
    ring
  rw [hz,mul_add]
  exact add_le_add hu (mul_le_mul_of_nonneg_right (margin_le a) hy)

def loss (a : Data) := min (cost a/(4*a.c)) (margin a^2/(2*a.c)) / 2
lemma loss_pos (ha : a.Valid) : 0 < loss a := by
  have := cost_pos ha
  have := margin_pos ha
  have := ha.c_pos
  unfold loss
  positivity

def crest (a : Data) (ω : ℝ) (z : ℂ) (α γ : ℝ) := rate α γ (U a ω z)/(1-α^2)
def peak (a : Data) (ω : ℝ) (z : ℂ) (α γ : ℝ) :=
  rate α γ (U a ω z)^2 / (2*(1-α^2))

lemma centered (ha : a.Valid) (h : Tilt a α γ) (hv : V ω z = α*U a ω z + γ) (l : ℝ) :
    G a ω z - G a ω (back z α l) =
      peak a ω z α γ - (1-α^2)/2*(l-crest a ω z α γ)^2 := by
  rw [gain hv,peak,crest]
  have := h.normal ha
  field_simp
  unfold rate
  ring

lemma gain_loss (ha : a.Valid) (h : Tilt a α γ) (hv : V ω z = α*U a ω z + γ)
    (hr : 0 ≤ rate α γ (U a ω z)) :
    peak a ω z α γ + loss a * (a.c*ω-nu a z)^2 ≤ φ a z := by
  let l := crest a ω z α γ
  let w := back z α l
  have hα := h.normal ha
  have hl : 0 ≤ l := div_nonneg hr hα.le
  have hs : rate α γ (U a ω w) = 0 := by
    unfold w l
    rw [Ut,crest]
    have : (1-α^2) * (rate α γ (U a ω z)/(1-α^2)) = rate α γ (U a ω z) :=
      mul_div_cancel₀ _ hα.ne'
    unfold rate at *
    linarith
  have ht := drop ha h hv hl
  rw [centered ha h hv,show l-crest a ω z α γ = 0 by exact sub_self _] at ht
  have hd : cost a/(4*a.c) * (nu a z - nu a w)^2 + peak a ω z α γ + φ a w ≤ φ a z := by
    unfold w l
    linarith only [ht]
  have hb := (at_rest ha h (residual hv l) hs).trans (le_max_left _ 0)
  have hi : margin a ^ 2/(2*a.c) * (a.c*ω-nu a w)^2 ≤ φ a w := by
    rw [div_mul_eq_mul_div,← sq_abs (a.c*ω-nu a w),← mul_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀
      (mul_nonneg (margin_pos ha).le (abs_nonneg _)) hb _) (by have := ha.c_pos; positivity)
  have h₁ : 2*loss a ≤ cost a/(4*a.c) := by
    rw [loss,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact min_le_left ..
  have h₂ : 2*loss a ≤ margin a ^ 2/(2*a.c) := by
    rw [loss,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact min_le_right ..
  have h₃ : (a.c*ω-nu a z)^2 ≤ 2*(nu a z-nu a w)^2+2*(a.c*ω-nu a w)^2 := by
    nlinarith [sq_nonneg ((nu a z-nu a w)+(a.c*ω-nu a w))]
  linarith only [hd,hi,mul_le_mul_of_nonneg_right h₁ (sq_nonneg (nu a z-nu a w)),
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg (a.c*ω-nu a w)),
    mul_le_mul_of_nonneg_left h₃ (loss_pos ha).le]

end Contour
end DelayedHopf
