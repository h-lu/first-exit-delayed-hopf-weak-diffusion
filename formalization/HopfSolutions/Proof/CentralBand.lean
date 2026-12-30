module

public import HopfSolutions.Proof.Projected

/-! Central band with the full source and the original normalisation, even beyond the truncation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Initial


open Band
variable {a : Data} {η r K : ℝ} {z : ℂ}

lemma Packets.middle (h : Packets a η r K z) (hr : 0 < r) (hK : 0 < K)
    (he : η ∈ Ioc 0 1) (hd : Real.exp (-r * (N a η:ℝ)) ≤ η^3) (m : ℤ) :
    ‖band a η (linearTrace a η) z 0 m / (η:ℂ)^2 + low a m‖ ≤
      2*K*η*decay r m := by
  have hη := he.1
  have hd' := decay_pos r m
  rw [band,zero_mul,zero_add]
  split_ifs with hm
  · have hh : high a η r m ≤ η^3 * decay r m := by
      simpa only [zero_mul,zero_add,decay_zero,one_mul,high] using
        small_far hr hd (distant_peak hm (show |(0:ℤ)| ≠ 1 by simp))
    have hg : ‖beamTrace a η z m‖ ≤ K*(η^3*decay r m) := by
      exact (h.peak m).trans (mul_le_mul (mul_le_of_le_one_right hK.le
        (Real.sqrt_le_one.mpr he.2)) hh (Real.exp_pos _).le hK.le)
    have hs := (h.small m).trans (mul_le_mul_of_nonneg_left (decay_shrink hr m) (by positivity))
    rw [div_add' _ _ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hη.ne')),
      mul_comm (low a m),norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg hη.le,
      div_le_iff₀ (by positivity), show linearTrace a η z m + (η:ℂ)^2*low a m =
        (linearTrace a η z m - beamTrace a η z m + (η:ℂ)^2*low a m) +
          beamTrace a η z m by ring]
    exact (norm_add_le_of_le hs hg).trans_eq (by ring)
  · have hl := small_far hr hd (w := (m:ℝ)) (outside_zero hm)
    rw [decay_zero,one_mul] at hl
    rw [zero_div,zero_add]
    have hp : η^3 ≤ η := pow_le_of_le_one hη.le he.2 (by decide)
    refine (h.src m).trans ((mul_le_mul_of_nonneg_left hl hK.le).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hp (by positivity)
      (by positivity)) hd'.le

end Initial
end DelayedHopf
