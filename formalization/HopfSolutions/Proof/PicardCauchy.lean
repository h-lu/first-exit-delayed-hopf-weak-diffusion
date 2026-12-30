module

public import HopfSolutions.Proof.PicardRegular

/-! Uniform Cauchy bounds and continuity of spatial derivatives in the time parameter. -/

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

variable {W₀ : ℝ → ℂ → ℂ}

def dz (F : Family) : Family := fun d t z => ((Persist.radius d.η):ℂ)*deriv (F d t) z

lemma cauchy (hr : R < r) (hf : RegularAt d r W₀) (hb : Controlled d r B W₀)
    (ht : t ∈ (life d.η)) (hz : z ∈ patch d R) :
    ‖((Persist.radius d.η):ℂ)*deriv (W₀ t) z‖ ≤ B/(r-R) := by
  have h := radius_pos d.small.1
  have hs : closedBall z ((r-R)*(Persist.radius d.η)) ⊆ patch d r := by
    apply closedBall_subset_ball'
    rw [dist_zero_right,sub_mul]
    linarith only [patch_iff.mp hz]
  have ha : Factor.Bound (W₀ t) z ((r-R)*(Persist.radius d.η)) B :=
    ⟨fun _ hw => hf.space _ ht _ (hs hw),fun _ hw => hb _ ht _ (hs hw)⟩
  have hp := sub_pos.mpr hr
  have hd := ha.deriv (z := z) (show 0 < (r-R)*(Persist.radius d.η) by positivity) (by simp)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg h.le]
  exact (mul_le_mul_of_nonneg_left hd h.le).trans_eq (by field_simp)

lemma RegularAt.deriv_time (hf : RegularAt d r W₀) (hb : Controlled d r B W₀)
    (hz : z ∈ patch d r) : ContinuousOn (fun t => deriv (W₀ t) z) (life d.η) := by
  intro t ht
  apply Dependence.derivative_limit (F := W₀) (h := W₀ t) isOpen_ball hz
    (eventually_mem_nhdsWithin.mono fun s hs w hw =>
      (hf.space s hs w hw).differentiableAt.differentiableWithinAt)
    (eventually_mem_nhdsWithin.mono fun s hs => hb s hs)
  exact fun w hw => hf.time _ hw _ ht

end Picard
end DelayedHopf
