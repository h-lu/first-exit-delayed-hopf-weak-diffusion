module

public import HopfSolutions.Proof.PicardPhysical

/-! Bounds in the physical spatial variable for the restricted approximation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Picard

open Metric Persist
variable {a : Data} {η χ s t r R x y v δ A B C D H K M P : ℝ}
variable {X : Space} {f g : ℂ → ℂ} {u : Trajectory} {z w : ℂ} {n m : ℕ}

variable {d : Frame} {l : Filter Frame} {F G U W V : Family}
variable {k b : ℝ} {κ : Frame → ℝ} {φ ψ : ℝ → ℂ}

lemma radius_scale (d : Frame) :
    d.η^2*scale d 2 ≤ (Persist.radius d.η)*d.η^(3/4:ℝ) := by
  have he := d.small.1
  rw [scale_two,Persist.radius,← Real.rpow_natCast,← Real.rpow_add he,← Real.rpow_add he]
  exact Real.rpow_le_rpow_of_exponent_ge he d.small.2 (by norm_num)

lemma gradient_bound (hB : 0 < B) (hf : AnalyticAt ℂ (F d t) (x:ℂ)) (hx : |x| ≤ reach d.η)
    (hh : ‖dz F d t x‖ ≤ B*scale d 2) :
    ‖LocalPDE.grad (d.η^2) (localize F d t) x‖ ≤ B*d.η^(3/4:ℝ) := by
  rw [LocalPDE.grad,(local_eq hx F t).deriv_eq,norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
  rw [axis_grad hf] at hh
  apply (mul_le_mul_iff_right₀ (radius_pos d.small.1)).mp
  calc
    _ = d.η^2*((Persist.radius d.η)*‖deriv (axis F d t) x‖) := by ring
    _ ≤ d.η^2*(B*scale d 2) := mul_le_mul_of_nonneg_left hh (sq_nonneg _)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left (radius_scale d) hB.le]

lemma scale_sixteen_pow (d : Frame) : scale d 128 = d.η^16 := by
  rw [scale_eq,show ((128:ℕ):ℝ)/8 = (16:ℕ) by norm_num,Real.rpow_natCast]

lemma velocity_error (a F d t z) :
    rateField a F d t z-speed d.χ (plateau a d.η)*field a F d t z =
      (velocity a F*field a F) d t z := by
  rw [rateField,add_mul,add_sub_cancel_left]
  rfl

end Picard
end DelayedHopf
