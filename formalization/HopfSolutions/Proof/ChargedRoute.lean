module

public import HopfSolutions.Proof.Route

/-! A uniform O(η) bound for the path integral tested against the common envelope. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Contour


variable {a : Data} {b e η ω : ℝ} {z : ℂ}

def factor (a : Data) := Real.exp (legCost a (price a))

lemma factor_pos (a : Data) : 0 < factor a := Real.exp_pos _

namespace Route
variable (p : Route a b e ω z)

lemma charge_step (ha : a.Valid) (he : η ∈ Ioc 0 1) (hb : Opening a η b)
    {t : ℝ} (ht : 0 ≤ t) :
    weight a η ω z (back z p.α t) * F a η b (back z p.α t) ≤
      factor a * F a η b z * Real.exp (-t/η) := by
  have hi := leg_bound ha he (price_pos ha).le hb p.top p.tilt p.residual ht
  rw [weight,F,scale_shift a η b (price a) _ z,mul_left_comm,factor,F,
    mul_comm (Real.exp (legCost ..)),mul_assoc,← Real.exp_add,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
    rw [neg_div,← sub_eq_add_neg]; exact hi)) (scale_pos he.1 ..).le

lemma charge_wall (ha : a.Valid) (he : η ∈ Ioc 0 1) (hb : Opening a η b) :
    weight a η ω z p.w * F a η b p.w ≤ factor a * F a η b z := by
  apply (p.charge_step ha he hb (reach_nonneg z)).trans
  exact mul_le_of_le_one_right (mul_nonneg (factor_pos _).le (F_pos he.1 ..).le)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (reach_nonneg z)) he.1.le))

lemma charge_entry (ha : a.Valid) (he : η ∈ Ioc 0 1) (hb : Opening a η b) (ho : ω ≤ 1)
    (hs : 2*price a*η^2 ≤ 1/4) {t : ℝ} (ht : 0 ≤ t) :
    weight a η ω z (back p.w p.β t) * F a η b (back p.w p.β t) ≤
      factor a * F a η b z * Real.exp (-t/(4*eps η)) := by
  have hi := entry_bound ha he.1 hb.toApex p.wall p.left p.slope ho ht (price_pos ha).le hs
  rw [weight_steps a η ω z p.w,F,scale_shift a η b (price a) _ p.w,mul_mul_mul_comm]
  refine mul_le_mul (p.charge_wall ha he hb) ?_ (mul_nonneg (weight_pos ..).le
    (Real.exp_pos _).le) (mul_nonneg (factor_pos _).le (F_pos he.1 ..).le)
  rw [weight,← Real.exp_add,Real.exp_le_exp]
  exact hi.trans_eq (by ring)

lemma charged_bound (ha : a.Valid) (he : η ∈ Ioc 0 1) (hb : Opening a η b) (ho : ω ≤ 1)
    (hs : 2*price a*η^2 ≤ 1/4) :
    p.charged η ≤ 5*factor a*η*F a η b z := by
  have hf := (weight_cont a η ω z).mul (F_cont a η b)
  have h₀ := mul_nonneg (factor_pos a).le (F_pos he.1 a b z).le
  have hd := eps_pos he.1
  have hu : eps η ≤ η := pow_le_of_le_one he.1.le he.2 (by decide)
  have h₁ := exponential_length (reach_nonneg z) he.1 h₀ hf
    (z := z) (α := p.α) (fun _ ht => p.charge_step ha he hb ht.1)
  have h₂ := exponential_length (p.nonneg ha hb.toApex)
    (by positivity : 0 < 4*eps η) h₀ hf (z := p.w) (α := p.β)
    (fun _ ht => p.charge_entry ha he hb ho hs ht.1)
  exact (add_le_add h₁ h₂).trans (by linarith only [mul_le_mul_of_nonneg_left hu h₀])

end Route

end Contour
end DelayedHopf
