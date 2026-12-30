module

public import HopfSolutions.Proof.JumpAmplitude

/-! One-sided limits and a common integrable bound after rescaling the inversion line. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Jump

open Bromwich Emission EvenIntegral

variable {a : Data} {b : Setup} {Y : Inner} {γ x y t v u r B C M : ℝ} {z c w h k : ℂ}

def scaled (a : Data) (Y : Inner) (γ r v : ℝ) :=
  diffKernel (vertical (r*γ) v)*amplitude a Y (vertical γ (v/r))

def upper (c : ℂ) := (Ioi (0:ℝ)).indicator (fun v : ℝ => diffKernel (Complex.I*v)*c)

lemma line_lim (γ v : ℝ) :
    Tendsto (fun r : ℝ => vertical (r*γ) v) (𝓝[>] 0) (𝓝 (Complex.I*v)) := by
  simpa [vertical] using
    ((show Continuous (fun r : ℝ => vertical (r*γ) v) by unfold vertical; fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))

lemma scale_lim (m : Model a b Y B) (hg : b.Kstar < γ) (ho : Outgoing a b Y c) (hv : v ≠ 0) :
    Tendsto (fun r => scaled a Y γ r v) (𝓝[>] 0) (𝓝 (upper c v)) := by
  have hh := (diff_cont (imaginary_slit hv)).tendsto.comp (line_lim γ v)
  rcases lt_or_gt_of_ne hv with hv|hv
  · have hd : Tendsto (fun r : ℝ => v/r) (𝓝[>] 0) atBot := by
      simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg hv
    have ht := hh.mul ((downward m hg.le).comp hd)
    rw [mul_zero] at ht
    rw [upper,indicator_of_notMem (show v ∉ Ioi (0:ℝ) from hv.not_gt)]
    exact ht
  have hu : Tendsto (fun r : ℝ => v/r) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hv
  rw [upper,indicator_of_mem (show v ∈ Ioi (0:ℝ) from hv)]
  exact hh.mul ((ho γ hg.le).1.comp hu)

lemma scale_bound (m : Model a b Y B) (hg : b.Kstar < γ) (hr : 0 < r) (hv : v ≠ 0) :
    ‖scaled a Y γ r v‖ ≤ envelope v * (Real.exp γ*B) := by
  have hp := (zero_lt_one.trans m.room).trans hg
  have ht := diff_bound (z := vertical (r*γ) v) (by rw [vert_re]; exact (mul_pos hr hp).le)
    (abs_pos.mpr hv) (by simpa using Complex.abs_im_le_norm (vertical (r*γ) v))
  have hu := amp_bound (m.shape _ (vert_mem hg.le (v/r)))
  rw [vert_re] at hu
  rw [scaled,norm_mul]
  exact mul_le_mul ht hu (norm_nonneg _) ((norm_nonneg _).trans ht)

lemma scale_cont (m : Model a b Y B) (hg : b.Kstar < γ) (hr : 0 < r) :
    Continuous (scaled a Y γ r) := by
  have hp := (zero_lt_one.trans m.room).trans hg
  have hd : Continuous (fun v => diffKernel (vertical (r*γ) v)) :=
    continuous_iff_continuousAt.mpr fun v => (diff_cont (z := vertical (r*γ) v)
      (Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [vert_re]; exact mul_pos hr hp)))).comp
        (vert_cont _).continuousAt
  exact hd.mul ((amp_cont m hg).comp (continuous_id.div_const _))

lemma scale_integral (m : Model a b Y B) (hg : b.Kstar < γ) (ho : Outgoing a b Y c) :
    Tendsto (fun r => ∫ v, scaled a Y γ r v) (𝓝[>] 0)
      (𝓝 (-Complex.I*(3/2)*Complex.Gamma (1/3)*c)) := by
  have he : (∫ v, upper c v) = -Complex.I*(3/2)*Complex.Gamma (1/3)*c := by
    rw [upper,integral_indicator measurableSet_Ioi,integral_mul_const,imaginary_integral]
  rw [← he]
  exact tendsto_integral_filter_of_dominated_convergence
    (fun v => envelope v * (Real.exp γ*B))
    (Drift.small.mono fun r hr => (scale_cont m hg hr.1).aestronglyMeasurable)
    (Drift.small.mono fun r hr => nonzero.mono fun v hv => scale_bound m hg hr.1 hv)
    (envelope_int.mul_const _) (nonzero.mono fun v hv => scale_lim m hg ho hv)

end Jump
end DelayedHopf
