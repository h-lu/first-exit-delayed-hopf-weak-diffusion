module

public import HopfSolutions.Proof.ArcKernelD

/-! Cauchy's integral on a time circle preserves holomorphic dependence on the diffusion parameter. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


variable {w z : ℂ}

lemma kernelD_sym (hw : w ∈ zone) (i j : Side) (hz : z ∈ disk) :
    Mirror (kernelD w i j z) := by
  intro n
  have hh (m) := (atMode m).hasFDerivAt.comp_hasDerivAt z (kernel_deriv hw i j hz)
  exact (hh (-n)).unique ((hh n).congr_of_eventuallyEq
    ((disk_open.eventually_mem hz).mono fun _ hy => (kernel_shape hw i j hy).sym n))

lemma kernelD_param (i j : Side) (hz : z ∈ disk) :
    DifferentiableOn ℂ (fun w => kernelD w i j z) zone := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (disk_open.mem_nhds hz)
  let γ := circleMap z r
  let b := fun θ => (1:ℂ)/(γ θ-z)^2
  let a := deriv γ
  have hm (θ) : γ θ ∈ disk := hs (Metric.sphere_subset_closedBall (circleMap_mem_sphere z hr.le θ))
  have hγ : Continuous γ := continuous_circleMap ..
  have hb : Continuous b := continuous_const.div ((hγ.sub continuous_const).pow 2)
    (fun _ => pow_ne_zero _ (sub_ne_zero.mpr (circleMap_ne_center hr.ne')))
  have ha : Continuous a := by
    unfold a γ
    simp_rw [funext (deriv_circleMap z r)]
    exact (continuous_circleMap ..).mul continuous_const
  let f := fun w θ => a θ • b θ • kernelHat w i j (γ θ)
  let μ := volume.restrict (Ioc 0 (2*π))
  have hi (w) (hw : w ∈ zone) : Integrable (f w) μ := by
    have hc := (kernel_time hw i j).continuousOn.comp_continuous hγ hm
    exact ((ha.smul (hb.smul hc)).intervalIntegrable 0 _).1
  have hn : Integrable (fun θ => ‖a θ‖*(‖b θ‖*1.45)) μ :=
    ((ha.norm.mul (hb.norm.mul continuous_const)).intervalIntegrable 0 _).1
  have hd : DifferentiableOn ℂ (fun w => ∫ θ, f w θ ∂μ) zone := by
    apply diff_average zone_open hi hn
    · exact Eventually.of_forall fun θ => (differentiableOn_const (c := a θ)).smul
        ((differentiableOn_const (c := b θ)).smul (kernel_param i j (hm θ)))
    refine Eventually.of_forall fun θ w hw => ?_
    rw [show f w θ = a θ • b θ • kernelHat w i j (γ θ) from rfl,norm_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (kernel_bound hw i j (hm θ)) (norm_nonneg _)) (norm_nonneg _)
  let c := 2*(π:ℂ)*Complex.I
  have hc : c ≠ 0 := by
    unfold c
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  refine ((differentiableOn_const (c := c⁻¹)).smul hd).congr ?_
  intro w hw
  have h := ((kernel_time hw i j).mono hs).deriv_eq_smul_circleIntegral hr
  rw [circleIntegral,intervalIntegral.integral_of_le (by positivity)] at h
  change kernelD w i j z = c⁻¹ • ∫ θ, f w θ ∂μ
  rw [show (∫ θ, f w θ ∂μ) = c • kernelD w i j z from h,inv_smul_smul₀ hc]

end Arc
end DelayedHopf
