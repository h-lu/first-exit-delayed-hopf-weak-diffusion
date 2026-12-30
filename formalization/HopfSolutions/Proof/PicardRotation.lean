module

public import HopfSolutions.Proof.PicardSource

/-! The carrier rotation at the frozen plateau and its exact time derivative. -/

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

def speed (χ P : ℝ) : ℂ := -Complex.I*(1+(χ:ℂ)*P)
def turn (χ P t : ℝ) := Complex.exp (speed χ P*t)
def rotation (a : Data) : Family := fun d t _ => turn d.χ (plateau a d.η) t

lemma speed_law (χ P : ℝ) :
    speed χ P = ((P:ℂ)-Complex.I)-beta χ*P := by unfold beta speed; ring

lemma turn_norm (χ P t) : ‖turn χ P t‖ = 1 := by
  rw [turn,Complex.norm_exp]
  simp [speed]

lemma turn_zero (χ P) : turn χ P 0 = 1 := by simp [turn]

lemma turn_deriv (χ P t) : HasDerivAt (turn χ P) (speed χ P*turn χ P t) t := by
  rw [mul_comm]
  simpa only [Complex.ofReal_one,mul_one] using! (((hasDerivAt_id' t).ofReal_comp.const_mul (speed χ P)).cexp)

lemma rotation_regular (a l r) : Regular l r (rotation a) :=
  Eventually.of_forall fun _ => ⟨fun _ _ _ _ => analyticAt_const,
    fun _ _ _ _ => (turn_deriv ..).continuousAt.continuousWithinAt⟩

lemma rotation_size (a l r) : Size l r 0 (rotation a) := by
  refine ⟨1,zero_lt_one,Eventually.of_forall fun _ _ _ _ _ => ?_⟩
  rw [rotation,turn_norm,scale_zero,one_mul]

lemma rotation_away (a l r) : Away l r (rotation a) :=
  Eventually.of_forall fun _ _ _ _ _ => Complex.exp_ne_zero _

lemma rev_rotation_size (a l r) : Size l r 0 (rotation a)⁻¹ := by
  refine ⟨1,zero_lt_one,Eventually.of_forall fun _ _ _ _ _ => ?_⟩
  simp only [rotation,Pi.inv_apply,norm_inv,turn_norm,inv_one,scale_zero,one_mul,le_refl]

end Picard
end DelayedHopf
