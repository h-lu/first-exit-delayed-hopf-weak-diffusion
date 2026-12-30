module

public import HopfSolutions.Proof.CompareGradient
public import HopfSolutions.Proof.PDEBarrier

/-! The physical gradient in a local coordinate, controlled by dissipation on the circle. -/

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

def lift (X : Space) (u₀ : Trajectory) (s x : ℝ) := u₀ s (X+(x:Space))

lemma lift_eq (x s : ℝ) (u₀ : Trajectory) :
    lift (x:Space) u₀ s = shift x (u₀ s) := by
  ext y
  simp [lift,shift]

lemma grad_eq {z : Profile} (hd : Heat.SpaceDeriv (u₀ s) z) (δ x : ℝ) :
    grad δ (lift (x:Space) u₀ s) = shift x (δ • z) := by
  rw [lift_eq]
  funext y
  rw [grad,(shift_der hd x y).deriv]
  rfl

lemma kernel_le (hx : x ∈ Icc (-r) r) (δ : ℝ) :
    cutoff δ r x ^ 2 ≤ 2*weight δ x := by
  have hk := cutoff_range hx δ
  have hd : cutoff δ r x ^ 2 ≤ decay δ x :=
    (show cutoff δ r x ^ 2 ≤ cutoff δ r x by rw [sq]; exact mul_le_of_le_one_left hk.1 (hk.2.trans (decay_le ..))).trans hk.2
  refine (hd.trans (decay_exp ..)).trans ?_
  rw [show -x/δ = -δ⁻¹*x by ring]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (right_pos ..).le) zero_le_two

lemma half_level (hγ : 0 < γ) (hr : r ∈ Icc 0 period)
    (δ x : ℝ) (p z : Profile) :
    γ * half δ r (shift x z) ≤ 2*level δ x γ p z := by
  let F := fun y => weight δ y * DampingEnergy.density γ (shift x p y) (shift x z y)
  have hc : Continuous F := level_cont ..
  have hn (y : ℝ) : 0 ≤ F y := mul_nonneg (weight_pos ..).le
    (add_nonneg (sq_nonneg _) (mul_nonneg hγ.le (sq_nonneg _)))
  have hm := intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
    (Eventually.of_forall hn) (hc.intervalIntegrable (μ := volume) 0 period)
  rw [level_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm zero_le_two)
  rw [half,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hr.1
    (((density_cont (shift_cont ..) δ r).intervalIntegrable ..).const_mul _)
    ((hc.intervalIntegrable ..).const_mul _) ?_
  intro t ht
  have hk := kernel_le (show t ∈ Icc (-r) r from ⟨(neg_nonpos.mpr hr.1).trans ht.1,ht.2⟩) δ
  unfold F DampingEnergy.density density
  linarith only [mul_le_mul_of_nonneg_right hk
    (show 0 ≤ γ*‖shift x z t‖^2 by positivity),
    mul_nonneg (weight_pos δ t).le (sq_nonneg ‖shift x p t‖)]

end LocalPDE
end DelayedHopf
