module

public import HopfSolutions.Proof.ChargedRoute

/-! Unweighted integrals along the same contours. Low frequencies obtain the full ε gain. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Contour


variable {a : Data} {b e η ω : ℝ} {z : ℂ}

def width (a : Data) := (1-a.q^2)/2
lemma width_pos (ha : a.Valid) : 0 < width a := half_pos (q_margin ha)

def integralCost (a : Data) := bellCost (width a) + 2
lemma integralCost_pos (ha : a.Valid) : 0 < integralCost a := by
  have := width_pos ha
  unfold integralCost bellCost
  positivity

namespace Route
variable (p : Route a b e ω z)

lemma gain_line (t : ℝ) :
    G a ω z - G a ω (back z p.α t) ≤ rate p.α p.γ (U a ω z)*t-width a*t^2 := by
  rw [gain p.residual,width]
  unfold rate
  linarith only [mul_le_mul_of_nonneg_right p.tilt.margin (sq_nonneg t)]

lemma low (ha : a.Valid) (he : 0 < η) (hb : Opening a η b) (ho : ω ≤ 1) (hl : 1/2 ≤ ω) :
    p.plain η ≤ (1/lowRate a + 2)*eps η := by
  have hp := eps_pos he
  have hr := lowRate_pos ha
  have hv := low_rate ha p.tilt p.residual p.top hb.small hl
  have hi (t : ℝ) (ht : 0 ≤ t) : weight a η ω z (back z p.α t) ≤
      1 * Real.exp (-t/(eps η/lowRate a)) := by
    rw [one_mul,weight,Real.exp_le_exp,div_div_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hp.le
    linarith only [p.gain_line t,mul_le_mul_of_nonneg_right hv ht,
      mul_nonneg (width_pos ha).le (sq_nonneg t)]
  have hw : weight a η ω z p.w ≤ 1 := by
    apply (hi _ (reach_nonneg z)).trans
    rw [one_mul,Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (reach_nonneg _)) (by positivity)
  have h₁ := exponential_length (reach_nonneg z) (div_pos hp hr) zero_le_one (weight_cont ..)
    (fun t ht => hi t ht.1)
  exact (add_le_add h₁ (p.entry ha he hb.toApex ho)).trans (by
    rw [add_mul,one_div,inv_mul_eq_div]
    nlinarith only [mul_le_mul_of_nonneg_right hw hp.le])

lemma plain_bell {C u : ℝ} (ha : a.Valid) (he : η ∈ Ioc 0 1) (hb : Apex a b)
    (ho : ω ≤ 1) (hc : 0 < C)
    (h : ∀ t, 0 ≤ t → weight a η ω z (back z p.α t) ≤
      C*Real.exp (-width a*(t-u)^2/eps η)) :
    p.plain η ≤ integralCost a * η^2 * C := by
  have hi := gaussian_length (reach_nonneg z) (width_pos ha) he.1 hc.le
    (weight_cont ..) (fun t ht => h t ht.1)
  have ht : eps η ≤ η^2 := pow_le_pow_of_le_one he.1.le he.2 (by decide)
  have hw : weight a η ω z p.w ≤ C := by
    apply (h _ (reach_nonneg z)).trans
    apply mul_le_of_le_one_right hc.le
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (width_pos ha).le) (sq_nonneg _)) (eps_pos he.1).le
  apply (add_le_add hi (p.entry ha he.1 hb ho)).trans
  unfold integralCost
  linarith only [mul_le_mul hw ht (eps_pos he.1).le hc.le]

lemma damping (ha : a.Valid) (he : η ∈ Ioc 0 1) (hb : Apex a b) (ho : ω ≤ 1)
    (hr : rate p.α p.γ (U a ω z) ≤ 0) :
    p.plain η ≤ integralCost a * η^2 := by
  rw [← mul_one (integralCost a * η^2)]
  apply p.plain_bell (u := 0) ha he hb ho zero_lt_one
  intro t ht
  rw [one_mul,sub_zero,weight,Real.exp_le_exp]
  apply div_le_div_of_nonneg_right _ (eps_pos he.1).le
  linarith only [p.gain_line t,mul_nonpos_of_nonpos_of_nonneg hr ht]

lemma peaked (ha : a.Valid) (he : η ∈ Ioc 0 1) (hb : Apex a b) (ho : ω ≤ 1) :
    p.plain η ≤ integralCost a * η^2 * Real.exp (peak a ω z p.α p.γ/eps η) := by
  apply p.plain_bell (u := crest a ω z p.α p.γ) ha he hb ho (Real.exp_pos _)
  intro t _
  rw [weight,← Real.exp_add,← add_div,Real.exp_le_exp,centered ha p.tilt p.residual,width]
  apply div_le_div_of_nonneg_right _ (eps_pos he.1).le
  linarith only [mul_le_mul_of_nonneg_right p.tilt.margin
    (sq_nonneg (t-crest a ω z p.α p.γ))]

end Route

end Contour
end DelayedHopf
