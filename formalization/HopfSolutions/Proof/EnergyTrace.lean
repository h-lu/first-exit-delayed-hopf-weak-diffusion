module

public import HopfSolutions.Proof.EnergyFlux

/-! Recovery of the point value from the weighted field and derivative. The estimate is uniform in the center. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace DampingEnergy

open Heat


variable {δ γ M : ℝ} {u y : Profile}

lemma eval_le {u y : ℂ} (hm : 1 ≤ M) (he : M^2*γ = 1) :
    ‖u‖^2 - 2*dot u y ≤ 2*M * density γ u y := by
  have hm0 := zero_lt_one.trans_le hm
  have h := (neg_le_abs (dot u y)).trans (abs_real_inner_le_norm u y)
  have h1 : 2*‖u‖*‖y‖ ≤ M*‖u‖^2 + M*γ*‖y‖^2 := by
    apply le_of_mul_le_mul_left _ hm0
    nlinarith only [sq_nonneg (M*‖u‖-‖y‖),congrArg (fun t => t*‖y‖^2) he]
  have hg : 0 ≤ γ := nonneg_of_mul_nonneg_right (zero_le_one.trans he.ge)
    (pow_pos hm0 2)
  unfold density
  linarith [mul_le_mul_of_nonneg_right hm (sq_nonneg ‖u‖),
    show 0 ≤ M*γ*‖y‖^2 by positivity]

def surface (δ x : ℝ) (u y : Profile) (t : ℝ) :=
  left δ t * (‖shift x u t‖^2 - 2*dot (shift x u t) (shift x y t))

lemma surface_cont (δ x : ℝ) (u y : Profile) : Continuous (surface δ x u y) := by
  unfold surface dot
  fun_prop

lemma surface_der (hd : 0 < δ) (hu : Scaled δ u y) (x t : ℝ) :
    HasDerivAt (fun t => -δ * (left δ t * ‖shift x u t‖^2)) (surface δ x u y t) t := by
  have h := (hu.deriv x t).inner ℝ (hu.deriv x t)
  simp only [real_inner_self_eq_norm_sq] at h
  convert ((left_der δ t).mul h).const_mul (-δ) using 1
  unfold surface dot
  rw [real_inner_smul_left,real_inner_smul_right,real_inner_comm (shift x u t) (shift x y t)]
  field_simp
  <;> ring

lemma trace (hd : 0 < δ) (he : δ ≤ 1) (hu : Scaled δ u y) (x : ℝ) (hM : 1 ≤ M)
    (hg : 0 < γ) (hm : M^2*γ = 1) :
    δ/2 * ‖u x‖^2 ≤ 2*M * level δ x γ u y := by
  have hh := (surface_cont δ x u y).intervalIntegrable (μ := volume) 0 period
  have hh' : (∫ t in (0:ℝ)..period, surface δ x u y t) =
      δ * (1-left δ period) * ‖u x‖^2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => surface_der hd hu x t) hh,
      shift_period,left_zero,show shift x u 0 = u x by simp [shift]]
    ring
  refine le_trans (b := ∫ t in (0:ℝ)..period, surface δ x u y t) ?_ ?_
  · rw [hh']
    exact mul_le_mul_of_nonneg_right (by nlinarith [trace_margin hd he]) (sq_nonneg _)
  rw [level_eq,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on period_pos.le hh
    (((level_cont δ x γ u y).intervalIntegrable _ _).const_mul _)
  intro t _
  have hm0 := zero_lt_one.trans_le hM
  have h := eval_le (u := shift x u t) (y := shift x y t) hM hm
  rw [surface,mul_left_comm (2*M)]
  refine (mul_le_mul_of_nonneg_left h (left_pos _ _).le).trans ?_
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (right_pos _ _).le)
    (by unfold density; positivity)

lemma profile_le (hd : 0 < δ) (he : δ ≤ 1) (hu : Scaled δ u y) (hM : 1 ≤ M)
    (hg : 0 < γ) (hm : M^2*γ = 1) {C : ℝ} (hc : 0 < C)
    (hb : ∀ x : ℝ, level δ x γ u y ≤ 2*δ*C) :
    ‖u‖ ≤ Real.sqrt (8*M*C) := by
  refine (ContinuousMap.norm_le _ (Real.sqrt_nonneg _)).mpr ?_
  intro X
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective X
  have h := (trace hd he hu x hM hg hm).trans
    (mul_le_mul_of_nonneg_left (hb x) (by linarith : 0 ≤ 2*M))
  have hh : ‖u x‖^2 ≤ 8*M*C := by
    apply le_of_mul_le_mul_left _ hd
    linarith
  exact Real.le_sqrt_of_sq_le hh

end DampingEnergy
end DelayedHopf
