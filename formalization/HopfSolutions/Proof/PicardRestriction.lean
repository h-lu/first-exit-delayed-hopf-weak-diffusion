module

public import HopfSolutions.Proof.PicardSpatialDerivatives
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Smooth restriction of local profiles to a real patch without changing their derivatives there. -/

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

def reach (η : ℝ) := Persist.radius η/4

lemma reach_pos (he : 0 < η) : 0 < reach η :=
  div_pos (radius_pos he) (by norm_num)

def bump (d : Frame) : ContDiffBump (0:ℝ) :=
  ⟨3*(Persist.radius d.η)/8,(Persist.radius d.η)/2,by have := radius_pos d.small.1; positivity,
    by linarith only [radius_pos d.small.1]⟩

def project (d : Frame) (x : ℝ) := bump d x*x
def localize (F : Family) (d : Frame) (t x : ℝ) := axis F d t (project d x)

lemma project_smooth (d : Frame) : ContDiff ℝ 2 (project d) :=
  (bump d).contDiff.mul contDiff_id

lemma project_in (d : Frame) (x : ℝ) : (project d x:ℂ) ∈ patch d (1/2) := by
  rw [patch_iff,Complex.norm_real,Real.norm_eq_abs,project]
  by_cases hx : |x| < (Persist.radius d.η)/2
  · rw [abs_mul,abs_of_nonneg (bump d).nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg x) (bump d).le_one).trans_lt
      (by linarith)
  have h : (bump d).rOut ≤ dist x (0:ℝ) := by
    rw [dist_zero_right,Real.norm_eq_abs]; exact le_of_not_gt hx
  rw [(bump d).zero_of_le_dist h,zero_mul,abs_zero]
  have := radius_pos d.small.1
  positivity

lemma project_eq (hx : |x| ≤ reach d.η) : project d =ᶠ[𝓝 x] id := by
  have h : x ∈ ball (0:ℝ) (bump d).rIn := by
    rw [mem_ball_zero_iff,Real.norm_eq_abs]
    change |x| < 3*(Persist.radius d.η)/8
    unfold reach at hx
    linarith only [hx,radius_pos d.small.1]
  filter_upwards [(bump d).eventuallyEq_one_of_mem_ball h] with y hy
  simp [project,hy]

lemma local_eq (hx : |x| ≤ reach d.η) (F t) :
    localize F d t =ᶠ[𝓝 x] axis F d t :=
  (project_eq hx).mono fun _ hy => congrArg (axis F d t) hy


lemma in_patch (hx : |x| ≤ reach d.η) : (x:ℂ) ∈ patch d (1/2) := by
  have h := project_in d x
  rwa [show project d x = x from (project_eq hx).eq_of_nhds] at h

lemma local_smooth (h : RegularAt d (1/2) (F d)) (ht : t ∈ (life d.η)) :
    ContDiff ℝ 2 (localize F d t) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hc : ContDiffAt ℂ 2 (F d t) (project d x:ℂ) :=
    (h.space _ ht _ (project_in d x)).contDiffAt
  exact (hc.restrict_scalars (𝕜 := ℝ)).comp (f := Complex.ofRealCLM ∘ project d) (g := F d t) x
    (Complex.ofRealCLM.contDiff.comp (project_smooth d)).contDiffAt

end Picard
end DelayedHopf
