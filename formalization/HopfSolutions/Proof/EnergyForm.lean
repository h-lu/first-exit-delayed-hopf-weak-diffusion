module

public import HopfSolutions.Proof.EnergyWeight
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The local quadratic functional on the Banach space of continuous profiles. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace DampingEnergy

open Heat


def shift (x : ℝ) (u : Profile) (t : ℝ) := u (x+t : ℝ)
@[fun_prop] lemma shift_cont (x : ℝ) (u : Profile) : Continuous (shift x u) :=
  u.continuous.comp ((AddCircle.continuous_mk' _).comp (continuous_const.add continuous_id))

lemma shift_period (x : ℝ) (u : Profile) : shift x u period = shift x u 0 := by
  simp [shift,period]

lemma shift_der {u v : Profile} (hu : SpaceDeriv u v) (x t : ℝ) :
    HasDerivAt (shift x u) (shift x v t) t := by
  unfold shift
  simpa only [mul_one,Function.comp_def,one_smul] using
    (hu (x+t)).scomp t ((hasDerivAt_id' t).const_add x)

def pair (δ x : ℝ) (u v : Profile) :=
  ∫ t in (0:ℝ)..period, weight δ t * dot (shift x u t) (shift x v t)

variable {δ : ℝ}

lemma weight_le (hd : 0 < δ) {t : ℝ} (ht : t ∈ Icc 0 period) :
    weight δ t ≤ 2 := by
  have hl : left δ t ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by simp [hd.le]) ht.1)
  have hr : right δ t ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr ht.2))
  unfold weight
  linarith

lemma pair_symm (δ x : ℝ) (u v : Profile) : pair δ x u v = pair δ x v u := by
  unfold pair dot
  exact intervalIntegral.integral_congr fun t _ => by simpa only [real_inner_comm (shift x u t) (shift x v t)]

lemma pair_add (δ x : ℝ) (u v w : Profile) :
    pair δ x (u+v) w = pair δ x u w + pair δ x v w := by
  have h (p : Profile) : Continuous fun t => weight δ t * dot (shift x p t) (shift x w t) :=
    (weight_cont _).mul ((shift_cont x p).inner (𝕜 := ℝ) (shift_cont x w))
  unfold pair
  simp only [show shift x (u+v) = fun t => shift x u t + shift x v t from rfl,
    dot,inner_add_left,mul_add]
  exact intervalIntegral.integral_add ((h u).intervalIntegrable _ _) ((h v).intervalIntegrable _ _)

lemma pair_smul (δ x c : ℝ) (u v : Profile) :
    pair δ x (c • u) v = c * pair δ x u v := by
  unfold pair
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  change weight δ t * inner ℝ (c • shift x u t) (shift x v t) = _
  rw [real_inner_smul_left,mul_left_comm]

lemma pair_bilin (hd : 0 < δ) (x : ℝ) :
    IsBoundedBilinearMap ℝ (fun p : Profile × Profile => pair δ x p.1 p.2) where
  add_left := pair_add δ x
  smul_left := pair_smul δ x
  add_right := fun u v w => by
    change pair δ x u (v+w) = _
    rw [pair_symm,pair_add,pair_symm _ _ v,pair_symm _ _ w]
  smul_right := fun c u v => by
    change pair δ x u (c • v) = _
    rw [pair_symm,pair_smul,pair_symm]
    rfl
  bound := by
    refine ⟨2*period,mul_pos zero_lt_two period_pos,fun u v => ?_⟩
    have h : ∀ t ∈ uIoc 0 period, ‖weight δ t * dot (shift x u t) (shift x v t)‖ ≤
        2 * (‖u‖ * ‖v‖) := by
      rw [uIoc_of_le period_pos.le]
      intro t ht
      rw [norm_mul,Real.norm_of_nonneg (weight_pos _ _).le,Real.norm_eq_abs]
      refine mul_le_mul (weight_le hd (Ioc_subset_Icc_self ht)) ?_ (abs_nonneg _) zero_le_two
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (u.norm_coe_le_norm _) (v.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))
    refine (intervalIntegral.norm_integral_le_of_norm_le_const h).trans_eq ?_
    rw [sub_zero,abs_of_pos period_pos]
    ring

lemma pair_der (hd : 0 < δ) (x : ℝ) {s : ℝ} {u : Trajectory} {v : Profile}
    (hu : HasDerivAt u v s) :
    HasDerivAt (fun r => pair δ x (u r) (u r)) (2*pair δ x (u s) v) s := by
  have h := ((pair_bilin hd x).hasFDerivAt (u s,u s)).comp_hasDerivAt s (hu.prodMk hu)
  rw [IsBoundedBilinearMap.deriv_apply] at h
  simpa only [Function.comp_def, pair_symm δ x v (u s),two_mul] using h

end DampingEnergy
end DelayedHopf
