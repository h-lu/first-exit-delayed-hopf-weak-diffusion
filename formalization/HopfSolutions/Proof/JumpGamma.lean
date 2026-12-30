module

public import HopfSolutions.Proof.JumpDerivative

/-! Removal of the damping on the positive imaginary ray and the exact complex constant. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Jump

open Bromwich Emission EvenIntegral

variable {a : Data} {b : Setup} {Y : Inner} {γ x y t v u r B C M : ℝ} {z c w h k : ℂ}

def damping (r : ℝ) : ℂ := r+Complex.I

lemma damping_re (r : ℝ) : (damping r).re = r := by simp [damping]
lemma damping_size (r : ℝ) : 1 ≤ ‖damping r‖ := by
  simpa [damping] using Complex.abs_im_le_norm (damping r)
lemma damping_lim : Tendsto damping (𝓝[>] 0) (𝓝 Complex.I) := by
  simpa [damping] using ((show Continuous damping by unfold damping; fun_prop).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))

lemma imaginary_slit (ht : t ≠ 0) : Complex.I*t ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  right
  simpa using ht

lemma imaginary_integral :
    (∫ t : ℝ in Ioi 0, diffKernel (Complex.I*t)) =
      -Complex.I*(3/2)*Complex.Gamma (1/3) := by
  let F (r t : ℝ) := diffKernel (damping r*t)
  have hv : Tendsto (fun r => ∫ t in Ioi 0, F r t) (𝓝[>] 0)
      (𝓝 (∫ t : ℝ in Ioi 0, diffKernel (Complex.I*t))) := by
    refine tendsto_integral_filter_of_dominated_convergence cost ?_ ?_ cost_int ?_
    · exact Drift.small.mono fun r hr => (ray_int
        (show 0 < (damping r).re by rw [damping_re]; exact hr.1) (damping_size r)).aestronglyMeasurable
    · filter_upwards [Drift.small] with r hr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hp : 0 < t := ht
      apply diff_bound _ hp
      · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le]
        exact le_mul_of_one_le_left hp.le (damping_size r)
      simpa [damping_re] using mul_nonneg hr.1.le hp.le
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (diff_cont (imaginary_slit (ne_of_gt ht))).tendsto.comp (damping_lim.mul_const _)
  have hl : Tendsto (fun r => ∫ t in Ioi 0, F r t) (𝓝[>] 0)
      (𝓝 (3/2*Complex.Gamma (1/3)/Complex.I)) := by
    apply (tendsto_const_nhds.div damping_lim Complex.I_ne_zero).congr'
    exact Drift.small.mono fun r hr =>
      (ray_integral (show 0 < (damping r).re by rw [damping_re]; exact hr.1)
        (damping_size r)).symm
  rw [tendsto_nhds_unique hv hl,Complex.div_I]
  ring

end Jump
end DelayedHopf
