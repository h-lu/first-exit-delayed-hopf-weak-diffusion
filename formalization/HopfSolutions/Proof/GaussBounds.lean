module

public import HopfSolutions.Proof.HalfGaussian

/-! Entire reflection identity and a two-term bound with no restriction on the imaginary part. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Initial


def normal := Real.sqrt (2*π)

lemma normal_pos : 0 < normal := by unfold normal; positivity

lemma half_reflect (z : ℂ) :
    half z + half (-z) = normal * Complex.exp (z^2/2) := by
  have e : half (-z) = ∫ r in Iic (0:ℝ), integrand z r := by
    have h : integrand (-z) = fun r => integrand z (-r) := by
      ext1 r
      unfold integrand
      congr 1
      push_cast
      ring
    rw [half,h,integral_comp_neg_Ioi,neg_zero]
  rw [e,half,← compl_Ioi,integral_add_compl measurableSet_Ioi (int_full z)]
  have hf := integral_cexp_quadratic (b := -(1/2:ℂ)) (by norm_num) (-z) 0
  unfold integrand normal
  simp only [add_zero,neg_mul,neg_neg] at hf
  simp only [neg_mul,sub_eq_add_neg]
  rw [hf]
  congr 1
  · rw [show (π:ℂ) / (1/2) = ((2*π:ℝ):ℂ) by push_cast; ring,
      Real.sqrt_eq_rpow,Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  congr 1
  ring

lemma half_bound {z : ℂ} (hz : 0 ≤ z.re) :
    ‖half z‖ ≤ normal/2 := by
  have ht := integrable_exp_neg_mul_sq (b := 1/2) (by norm_num)
  refine (norm_integral_le_of_norm_le ht.integrableOn ?_).trans_eq ?_
  rotate_left
  · rw [integral_gaussian_Ioi,normal,show π/(1/2)=2*π by ring]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [modulus,Real.exp_le_exp]
  exact sub_le_self _ (mul_nonneg hz (le_of_lt hr))

lemma half_tail {z : ℂ} (hz : z.re < 0) :
    ‖half z‖ ≤ normal/2 + normal*Real.exp ((z^2/2).re) := by
  rw [eq_sub_of_add_eq (half_reflect z)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg normal_pos.le,Complex.norm_exp,add_comm]
  exact add_le_add_left (half_bound (by rw [Complex.neg_re]; exact neg_nonneg.mpr hz.le)) _

lemma half_error {z : ℂ} (hz : 0 < z.re) :
    ‖half z - z⁻¹‖ ≤ (z.re^2)⁻¹ := by
  have hd := (int_differential z).2.unique (half_deriv z)
  have hb : ‖z*half z-1‖ ≤ z.re⁻¹ := by
    rw [← hd]
    have ht := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0
    refine (norm_integral_le_of_norm_le ht ?_).trans_eq ?_
    rotate_left
    · rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hz)]
      simp
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have h0 : 0 < r := hr
    rw [differential,norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg h0.le,modulus,
      sub_eq_add_neg,Real.exp_add,neg_mul z.re,mul_right_comm]
    apply mul_le_of_le_one_left (Real.exp_pos _).le
    rw [neg_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one]
    exact (show r ≤ (1/2)*r^2+1 by nlinarith [sq_nonneg (r-1)]).trans (Real.add_one_le_exp _)
  have hp : z.re ≤ ‖z‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have hn := (norm_pos_iff.mp (hz.trans_le hp))
  apply le_of_mul_le_mul_left _ hz
  refine (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans ?_
  rw [← norm_mul,mul_sub,mul_inv_cancel₀ hn,show z.re*(z.re^2)⁻¹=z.re⁻¹ by field_simp]
  exact hb

end Initial
end DelayedHopf
