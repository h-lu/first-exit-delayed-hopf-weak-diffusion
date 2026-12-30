module

public import HopfSolutions.Proof.LinearMode
public import HopfSolutions.Proof.Synthesis
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries

/-! Smoothing and the Bielecki weight for any positive sweep parameter. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Heat


def rate (a : Data) (k : ℝ) (j : ℤ) := k + a.R * (j : ℝ)^2
def rho (a : Data) (k : ℝ) (j : ℤ) := (rate a k j)⁻¹
def slope (a : Data) (η k : ℝ) := (a.p+1) / eps η + k
def scale (l t : ℝ) := Real.exp (-l*t)

lemma scale_pos (l t : ℝ) : 0 < scale l t := Real.exp_pos _

variable {a : Data} {η k : ℝ}

lemma rate_pos (ha : a.Valid) (hk : 0 < k) (j : ℤ) : 0 < rate a k j :=
  add_pos_of_pos_of_nonneg hk (mul_nonneg ha.R_pos.le (sq_nonneg _))

lemma rho_pos (ha : a.Valid) (hk : 0 < k) (j : ℤ) : 0 < rho a k j :=
  inv_pos.mpr (rate_pos ha hk _)

lemma rho_sum (ha : a.Valid) (hk : 0 < k) : Summable (rho a k) := by
  have hu := (Real.summable_one_div_int_pow (p := 2)).mpr (by norm_num)
  apply (finite_singleton (0 : ℤ)).summable_compl_iff.mp
  refine ((hu.mul_left a.R⁻¹).comp_injective (Subtype.val_injective (p := fun j : ℤ => j ∈ ({0}:Set ℤ)ᶜ))).of_norm_bounded ?_
  rintro ⟨j,hj⟩
  have hj0 : (j:ℝ) ≠ 0 := Int.cast_ne_zero.mpr hj
  change ‖rho a k j‖ ≤ a.R⁻¹ * (1/(j:ℝ)^2)
  rw [Real.norm_of_nonneg (rho_pos ha hk j).le,one_div,← mul_inv]
  rw [rho,← one_div,← one_div]
  exact one_div_le_one_div_of_le (mul_pos ha.R_pos (sq_pos_of_ne_zero hj0))
    (le_add_of_nonneg_left hk.le)

lemma rho_zero (ha : a.Valid) : Tendsto (fun k => ∑' j, rho a k j) atTop (𝓝 0) := by
  suffices h : Tendsto (fun k => ∑' j, rho a k j) atTop (𝓝 (∑' _j : ℤ, (0:ℝ))) by simpa using h
  apply tendsto_tsum_of_dominated_convergence (f := rho a) (rho_sum ha zero_lt_one)
  · intro j
    exact (tendsto_atTop_mono (fun k => le_add_of_nonneg_right
      (mul_nonneg ha.R_pos.le (sq_nonneg (j:ℝ)))) tendsto_id).inv_tendsto_atTop
  filter_upwards [eventually_ge_atTop (1:ℝ)] with k hk j
  rw [Real.norm_of_nonneg (rho_pos ha (zero_lt_one.trans_le hk) j).le]
  rw [rho,rho,← one_div,← one_div]
  exact one_div_le_one_div_of_le (rate_pos ha zero_lt_one _) (add_le_add_left hk _)

lemma weighted_kernel (ha : a.Valid) (hη : 0 < η) (k : ℝ) (j : ℤ) {s r : ℝ}
    (hrs : r ≤ s) (hs : s ∈ a.window) :
    scale (slope a η k) s * ‖kernel a η j s r‖ ≤
      Real.exp (rate a k j * (r-s)) * scale (slope a η k) r := by
  have he := eps_pos hη
  rw [kernel_norm,zeta_re' ha]
  unfold scale rate slope
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hrs) (show 0 ≤ 2*(a.p+1)-s-r by linarith [hs.2])]

lemma int_exp {q : ℝ} (hq : 0 < q) (l s : ℝ) :
    (∫ r in l..s, Real.exp (q * (r-s))) ≤ q⁻¹ := by
  have hd : ∀ r : ℝ, HasDerivAt (fun y => Real.exp (q * (y-s)) / q)
      (Real.exp (q*(r-s))) r := by
    intro r
    convert ((((hasDerivAt_id' r).sub_const s).const_mul q).exp.div_const q) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (by exact (show Continuous (fun r => Real.exp (q*(r-s))) by fun_prop).intervalIntegrable _ _)]
  simp only [sub_self,mul_zero,Real.exp_zero,one_div]
  exact sub_le_self _ (by positivity)

end Heat
end DelayedHopf
