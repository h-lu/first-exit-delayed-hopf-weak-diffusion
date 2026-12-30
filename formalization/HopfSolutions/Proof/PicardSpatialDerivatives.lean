module

public import HopfSolutions.Proof.PicardEquation

/-! Real-axis derivatives of holomorphic profiles, with exact fast-space factors. -/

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

def axis (F : Family) (d : Frame) (t x : ℝ) := F d t x

lemma along (hz : AnalyticAt ℂ f (x:ℂ)) :
    HasDerivAt (fun y : ℝ => f y) (deriv f x) x :=
  hz.differentiableAt.hasDerivAt.comp_ofReal

lemma along_twice (hz : AnalyticAt ℂ f (x:ℂ)) :
    HasDerivAt (deriv (fun y : ℝ => f y)) (deriv (deriv f) x) x := by
  apply (along hz.deriv).congr_of_eventuallyEq
  filter_upwards [Complex.continuous_ofReal.continuousAt.eventually hz.eventually_analyticAt]
    with y hy
  exact (along hy).deriv

lemma second_axis (h : AnalyticAt ℂ (F d t) (x:ℂ)) :
    iteratedDeriv 2 (axis F d t) x = deriv (deriv (F d t)) x := by
  rw [iteratedDeriv_succ,iteratedDeriv_one]
  exact (along_twice h).deriv

lemma axis_grad (h : AnalyticAt ℂ (F d t) (x:ℂ)) :
    ‖dz F d t x‖ = (Persist.radius d.η)*‖deriv (axis F d t) x‖ := by
  rw [dz,norm_mul,Complex.norm_real,Real.norm_of_nonneg (radius_pos d.small.1).le]
  rw [show deriv (axis F d t) x = deriv (F d t) x from (along h).deriv]

lemma second_norm (h : AnalyticAt ℂ (F d t) (x:ℂ)) :
    ‖second F d t x‖ = (Persist.radius d.η)^2*‖iteratedDeriv 2 (axis F d t) x‖ := by
  unfold second dz
  rw [deriv_const_mul _ h.deriv.differentiableAt,norm_mul,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg (radius_pos d.small.1).le,second_axis h,sq,mul_assoc]

end Picard
end DelayedHopf
