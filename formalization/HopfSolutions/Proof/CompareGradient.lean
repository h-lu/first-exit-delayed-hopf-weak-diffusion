module

public import HopfSolutions.Proof.CompareTrace

/-! Separating the two spatial derivatives in the trace estimate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace LocalPDE

open DampingEnergy
variable {a : Data} {b : Setup} {η χ χ₀ δ γ ε A B C D M K L l r s t x y R H q h : ℝ}
variable {u v w g f : ℝ → ℂ} {P Q U V : ℝ → ℝ → ℂ} {X : Space} {u₀ : Trajectory}

lemma grad_sub (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (δ x : ℝ) :
    grad δ (u-v) x = grad δ u x - grad δ v x := by
  have h := ((hu.differentiable (by decide) x).hasDerivAt.sub
    (hv.differentiable (by decide) x).hasDerivAt).deriv
  unfold grad
  rw [h,smul_sub]

lemma half_sub (hr : 0 ≤ r) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (δ : ℝ) :
    half δ r (grad δ (u-v)) ≤ 2*half δ r (grad δ u)+2*half δ r (grad δ v) := by
  have hi := (density_cont (grad_cont hu δ) δ r).intervalIntegrable (μ := volume) 0 r
  have hj := (density_cont (grad_cont hv δ) δ r).intervalIntegrable (μ := volume) 0 r
  unfold half
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hi.const_mul _) (hj.const_mul _)]
  refine intervalIntegral.integral_mono_on hr
    ((density_cont (grad_cont (hu.sub hv) δ) δ r).intervalIntegrable ..)
    ((hi.const_mul _).add (hj.const_mul _)) ?_
  intro x _
  simp only [density,grad_sub hu hv]
  have h : ‖grad δ u x - grad δ v x‖^2 ≤ 2*‖grad δ u x‖^2 + 2*‖grad δ v x‖^2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le ..) 2).trans ?_
    nlinarith [sq_nonneg (‖grad δ u x‖ - ‖grad δ v x‖)]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (cutoff δ r x))]

lemma half_bound (hr : 0 ≤ r) (hu : ContDiff ℝ 2 u)
    (hb : ∀ x ∈ Icc (-r) r, ‖grad δ u x‖ ≤ K) :
    half δ r (grad δ u) ≤ 2*r*K^2 :=
  (half_le hr (grad_cont hu _) _).trans (mass_le hr (grad_cont hu _) hb _)

end LocalPDE
end DelayedHopf
