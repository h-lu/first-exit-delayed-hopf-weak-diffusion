module

public import HopfSolutions.Proof.EndpointWeights

/-! The logarithmic derivative in the even convolution is integrable uniformly up to one. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace EvenFlow

open Arc


lemma unit_reflect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    (∫ t, f (1-t) ∂unit) = ∫ t, f t ∂unit := by
  rw [← integral_unit,intervalIntegral.integral_comp_sub_left,sub_self,sub_zero,integral_unit]

lemma logWeight_integral : (∫ t, logWeight t ∂unit) = 1 := by
  rw [show logWeight = fun t => (fun u => |Real.log u|) (1-t) from rfl,unit_reflect]
  have he : (∫ t, |Real.log t| ∂unit) = ∫ t, -Real.log t ∂unit :=
    integral_congr_ae (unit_mem.mono fun _ ht => abs_of_nonpos (Real.log_nonpos ht.1.le ht.2.le))
  rw [he,integral_neg,← integral_unit,integral_log]
  simp

lemma logPower (t : ℝ) (ht : 0 < t) (h : t ≤ 1) :
    ((3/2:ℝ)*t^(3/2-1:ℝ)) • (|Real.log (t^(3/2:ℝ))| *(t^(3/2:ℝ))^(-(1/3):ℝ)) =
      -(9/4)*Real.log t := by
  rw [smul_eq_mul,Real.log_rpow ht,abs_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (Real.log_nonpos ht.le h)),
    ← Real.rpow_mul ht.le]
  have he : t^(3/2-1:ℝ)*t^((3/2:ℝ)*(-(1/3))) = 1 := by
    rw [← Real.rpow_add ht]
    norm_num
  linear_combination -(9/4)*Real.log t*he

lemma logWeight_f_integral : (∫ t, logWeight t*fWeight t ∂unit) = 9/4 := by
  let g := fun u : ℝ => |Real.log u| *u^(-(1/3):ℝ)
  have h := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (a := 0) (b := 1)
    (f := fun t : ℝ => t^(3/2:ℝ)) (f' := fun t => (3/2:ℝ)*t^(3/2-1:ℝ))
    (g := g) (Real.continuous_rpow_const (by norm_num)).continuousOn
    (fun _ _ => Real.hasDerivAt_rpow_const (Or.inr (by norm_num)))
    (fun t ht => by
      have : 0 ≤ t := by simpa using (le_of_lt ht.1 : min (0:ℝ) 1 ≤ t)
      positivity)
  change (∫ t, g (1-t) ∂unit) = _
  rw [unit_reflect,← integral_unit]
  rw [Real.zero_rpow (by norm_num : (3/2:ℝ) ≠ 0),Real.one_rpow] at h
  rw [← h,integral_unit]
  apply (integral_congr_ae (g := fun t => -(9/4)*Real.log t)
    (unit_mem.mono fun t ht => logPower t ht.1 ht.2.le)).trans
  rw [integral_const_mul,← integral_unit,integral_log]
  norm_num

lemma logWeight_int : Integrable logWeight unit := by
  by_contra h
  have hi := logWeight_integral
  rw [integral_undef h] at hi
  norm_num at hi

lemma logWeight_f_int : Integrable (fun t => logWeight t*fWeight t) unit := by
  by_contra h
  have hi := logWeight_f_integral
  rw [integral_undef h] at hi
  norm_num at hi

def envelope (t : ℝ) := fWeight t + logWeight t*fWeight t

lemma envelope_int : Integrable envelope unit := fWeight_int.add logWeight_f_int
lemma envelope_integral : (∫ t, envelope t ∂unit) = 15/4 := by
  unfold envelope
  rw [integral_add fWeight_int logWeight_f_int,logWeight_f_integral,
    ← integral_unit,fWeight_integral zero_le_one le_rfl,rho_one,rho_zero]
  norm_num

end EvenFlow
end DelayedHopf
