module

public import HopfSolutions.Proof.JumpGamma

/-! The vertical amplitude is bounded everywhere and vanishes downwards. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Jump

open Bromwich Emission EvenIntegral

variable {a : Data} {b : Setup} {Y : Inner} {γ x y t v u r B C M : ℝ} {z c w h k : ℂ}

def amplitude (a : Data) (Y : Inner) (z : ℂ) := gauge z * slowMode a Y z

lemma amp_bound (hs : Shape a Y B z) : ‖amplitude a Y z‖ ≤ Real.exp z.re*B := by
  rw [amplitude,norm_mul,gauge_norm]
  apply (mul_le_mul_of_nonneg_left hs.central (by positivity)).trans_eq
  have hp := zero_lt_one.trans_le hs.large
  have hne := (Real.rpow_pos_of_pos hp (2/3:ℝ)).ne'
  field_simp

lemma amp_decay (hs : Shape a Y B z) (hz : z.im ≤ 0) :
    ‖amplitude a Y z‖ ≤ Real.exp z.re*B*((1+Real.log ‖z‖)/‖z‖^(1/3:ℝ)) := by
  rw [amplitude,norm_mul,gauge_norm]
  apply (mul_le_mul_of_nonneg_left (hs.incoming hz) (by positivity)).trans_eq
  have hp := zero_lt_one.trans_le hs.large
  have hne := (Real.rpow_pos_of_pos hp (1/3:ℝ)).ne'
  have he : ‖z‖^(2/3:ℝ) * ‖z‖^(1/3:ℝ) = ‖z‖ := by
    rw [← Real.rpow_add hp]
    norm_num
  field_simp
  linear_combination B * (1+Real.log ‖z‖) * he

lemma downward (m : Model a b Y B) (hg : b.Kstar ≤ γ) :
    Tendsto (fun v => amplitude a Y (vertical γ v)) atBot (𝓝 0) := by
  have hc : Tendsto (fun v => ‖vertical γ v‖) atBot atTop := by
    refine tendsto_atTop_mono (fun v => ?_) tendsto_neg_atBot_atTop
    exact (neg_le_abs v).trans (by simpa using Complex.abs_im_le_norm (vertical γ v))
  have hd := ((tendsto_log_part (by norm_num : (0:ℝ)<1/3) 1).comp hc).const_mul
    (Real.exp γ*B)
  rw [mul_zero] at hd
  apply squeeze_zero_norm' _ hd
  filter_upwards [eventually_le_atBot (0:ℝ)] with v hv
  have he := amp_decay (m.shape _ (vert_mem hg v)) (by rwa [vert_im])
  rwa [vert_re] at he

lemma amp_cont (m : Model a b Y B) (hg : b.Kstar < γ) :
    Continuous (fun v => amplitude a Y (vertical γ v)) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  have hz := (show b.Kstar < (vertical γ v).re by rwa [vert_re])
  have hp := (zero_lt_one.trans m.room).trans hz
  have hh : DifferentiableAt ℂ Y.H (vertical γ v) := m.analytic (by simp) hz
  have hm : ContinuousAt (slowMode a Y) (vertical γ v) :=
    ((Arc.atMode 0).continuous.continuousAt.comp hh.continuousAt).sub continuousAt_const
  exact ((gauge_D hp).continuousAt.mul hm).comp (vert_cont γ).continuousAt

end Jump
end DelayedHopf
