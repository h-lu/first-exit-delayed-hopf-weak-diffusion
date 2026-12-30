module

public import HopfSolutions.Proof.PicardKernel

/-! The integrating factor and the derivative up to either endpoint of the time interval. -/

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

def factor (k t : ℝ) : ℂ := Real.exp (k*t)

lemma formula (k φ t) :
    duhamel k φ t = factor (-k) t*(∫ s in (0:ℝ)..t, factor k s*φ s) := by
  rw [duhamel,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [← mul_assoc,factor,factor,← Complex.ofReal_mul,← Real.exp_add,
    show -k*t+k*s = -k*(t-s) by ring]
  rfl

lemma factor_deriv (k t) : HasDerivAt (factor k) ((k:ℂ)*factor k t) t := by
  have h := (((hasDerivAt_id' t).const_mul k).exp).ofReal_comp
  simpa only [mul_one,Complex.ofReal_mul,mul_comm] using! h

lemma factor_cont (k) : Continuous (factor k) :=
  continuous_iff_continuousAt.mpr fun _ => (factor_deriv ..).continuousAt

lemma duhamel_deriv (k) (hf : ContinuousOn φ (Icc 0 b)) (ht : t ∈ Icc 0 b) :
    HasDerivWithinAt (duhamel k φ) (φ t-(k:ℂ)*duhamel k φ t) (Icc 0 b) t := by
  have hc := (factor_cont k).continuousOn.mul hf
  have hh := (factor_deriv (-k) t).hasDerivWithinAt.mul (Tracks.integral_deriv hc ht)
  have h : factor (-k) t*factor k t = 1 := by
    rw [factor,factor,← Complex.ofReal_mul,← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero,
      Complex.ofReal_one]
  rw [show duhamel k φ = _ from funext (formula k φ)]
  convert hh using 1
  simp only [Pi.mul_apply]
  rw [Complex.ofReal_neg,← mul_assoc (factor (-k) t) (factor k t),h]
  ring

end Picard
end DelayedHopf
