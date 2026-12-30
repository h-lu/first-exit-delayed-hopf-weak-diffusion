module

public import HopfSolutions.Proof.Gaussian
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The half-line Gaussian transform used to continue a mode to a complex endpoint. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Initial


open Complex (re im)

def integrand (z : ℂ) (r : ℝ) := Complex.exp (-(1/2:ℂ)*r^2 - z*r)
def half (z : ℂ) := ∫ r in Ioi (0:ℝ), integrand z r
def differential (z : ℂ) (r : ℝ) := integrand z r * (-r)

lemma int_full (z : ℂ) : Integrable (integrand z) := by
  have h := integrable_cexp_quadratic' (b := -(1/2:ℂ)) (by norm_num) (-z) 0
  unfold integrand
  simpa only [add_zero,neg_mul,sub_eq_add_neg] using! h

lemma modulus (z : ℂ) (r : ℝ) :
    ‖integrand z r‖ = Real.exp (-(1/2)*r^2 - z.re*r) := by
  rw [integrand,Complex.norm_exp]
  congr 1
  simp [pow_two,Complex.mul_re]

lemma diff_z (z : ℂ) (r : ℝ) :
    HasDerivAt (fun t => integrand t r) (differential z r) z := by
  unfold integrand differential
  simpa only [one_mul,integrand] using
    ((((hasDerivAt_id' z).mul_const (r:ℂ)).const_sub (-(1/2:ℂ)*r^2)).cexp)

lemma diff_r (z : ℂ) (r : ℝ) :
    HasDerivAt (integrand z) (differential z r - z * integrand z r) r := by
  unfold integrand differential
  convert ((((hasDerivAt_id' r).ofReal_comp.pow 2).const_mul (-(1/2:ℂ))).sub
    ((hasDerivAt_id' r).ofReal_comp.const_mul z)).cexp using 1
  <;> simp only [integrand,Nat.cast_ofNat,Complex.ofReal_one,Pi.sub_apply,Pi.pow_apply,Pi.mul_apply] <;> ring

lemma int_differential (z : ℂ) : IntegrableOn (differential z) (Ioi 0) ∧
    HasDerivAt half (∫ r in Ioi (0:ℝ), differential z r) z := by
  let B := (z.re-1)^2
  let g := fun r : ℝ => Real.exp B * (r * Real.exp (-(1/4)*r^2))
  have hg : Integrable g :=
    (integrable_mul_exp_neg_mul_sq (b := 1/4) (by norm_num)).const_mul _
  have hs : {w : ℂ | z.re - 1 < w.re} ∈ 𝓝 z :=
    Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (sub_one_lt _))
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := integrand) (F' := differential)
    hs (Eventually.of_forall fun w => (int_full w).integrableOn.aestronglyMeasurable)
    (int_full z).integrableOn (show Continuous (differential z) by
      unfold differential integrand; fun_prop).aestronglyMeasurable ?_
    hg.integrableOn (Eventually.of_forall fun r w _ => diff_z w r)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr w hw
  have h0 : 0 < r := hr
  have hh : z.re-1 < w.re := hw
  rw [differential,norm_mul,modulus,norm_neg,Complex.norm_real,Real.norm_of_nonneg h0.le]
  unfold g
  rw [mul_left_comm,← Real.exp_add,mul_comm _ r]
  apply mul_le_mul_of_nonneg_left _ h0.le
  rw [Real.exp_le_exp]
  unfold B
  nlinarith [sq_nonneg (r/2+(z.re-1))]

lemma tendsto_integrand (z : ℂ) : Tendsto (integrand z) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [modulus]
  apply Real.tendsto_exp_atBot.comp
  apply tendsto_atBot_mono (f := fun r : ℝ => z.re^2 + (-1/4)*r^2)
  · intro r
    nlinarith [sq_nonneg (r/2+z.re)]
  exact tendsto_const_nhds.add_atBot
    (tendsto_const_nhds.neg_mul_atTop (by norm_num : (-1/4:ℝ) < 0)
      (tendsto_pow_atTop (by decide : 2 ≠ 0)))

lemma half_deriv (z : ℂ) : HasDerivAt half (z*half z-1) z := by
  obtain ⟨hi,hd⟩ := int_differential z
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun r _ => diff_r z r)
    (hi.sub ((int_full z).integrableOn.const_mul z)) (tendsto_integrand z)
  rw [integral_sub hi ((int_full z).integrableOn.const_mul z),integral_const_mul,
    show integrand z 0 = 1 by simp [integrand],zero_sub] at h
  rwa [show z * half z - 1 = ∫ r in Ioi (0:ℝ), differential z r by
    unfold half; rw [sub_eq_iff_eq_add] at h; rw [h]; ring]

end Initial
end DelayedHopf
