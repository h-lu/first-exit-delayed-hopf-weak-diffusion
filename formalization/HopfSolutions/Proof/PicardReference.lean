module

public import HopfSolutions.Proof.PicardPath

/-! Quantitative reference profiles on real intervals for long-time stability. -/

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
variable {Y Z : ℝ → ℝ → ℂ}

structure Reference (a : Data) (η χ : ℝ) (u : Trajectory) (X : Space) (s B : ℝ)
    (Y Z : ℝ → ℝ → ℂ) : Prop where
  path : LocalPDE.Path 0 (1/η) (reach η) B Y Z
  initial : ∀ x : ℝ, |x| ≤ reach η → ‖u s (X+(x:Space))-Y 0 x‖ ≤ B*η^16
  rotation : ∀ t ∈ life η, ∀ x : ℝ, |x| ≤ reach η →
    ‖Y t x-turn χ (plateau a η) t*Y 0 x‖ ≤ B*√η
  square : ∀ t ∈ life η, ∀ x : ℝ, |x| ≤ reach η →
    |‖Y t x‖^2-plateau a η| ≤ B*η^(3/2:ℝ)
  gradient : ∀ t ∈ life η, ∀ x : ℝ, |x| ≤ reach η →
    ‖LocalPDE.grad (η^2) (Y t) x‖ ≤ B*η^(3/4:ℝ)
  speed : ∀ t ∈ life η, ∀ x : ℝ, |x| ≤ reach η →
    ‖Z t x-Picard.speed χ (plateau a η)*Y t x‖ ≤ B*η^(3/2:ℝ)
  residual : ∀ t ∈ life η, ∀ x : ℝ, |x| ≤ reach η →
    ‖Z t x-rhs a η χ X (era η s t) (Y t) x‖ ≤ B*η^16

lemma touch (ha : Sheet a d.η u d.X d.s A d.f) (hb : A ≤ B) (hB : 0 < B)
    (hs : 24*(Persist.radius d.η) ≤ Fast.width d.η/4) (hx : |x| ≤ reach d.η) (F) :
    ‖u d.s (d.X+(x:Space))-localize (field a F) d 0 x‖ ≤ B*d.η^16 := by
  rw [local_value hx,field_zero]
  have hx' : |x| ≤ Fast.width d.η/4 := by
    unfold reach at hx
    linarith only [hx,hs,radius_pos d.small.1]
  have he := d.small.1
  exact (ha.trace x hx').trans (mul_le_mul hb
    (pow_le_pow_of_le_one he.le d.small.2 (by decide)) (by positivity) hB.le)

end Picard
end DelayedHopf
