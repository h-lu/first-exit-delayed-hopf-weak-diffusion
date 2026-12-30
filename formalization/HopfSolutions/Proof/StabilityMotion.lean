module

public import HopfSolutions.Proof.StabilityPath

/-! Exact splitting of the time derivative into reaction, transport and diffusion. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Stability

open DampingEnergy LocalPDE Persist Picard
variable {a : Data} {η χ s t r R x y z v δ ε A B C D H K M P c q b m j T : ℝ}
variable {u : Trajectory} {X : Space}
variable {w w' V V' g h e k Z W ξ ζ ω β : ℂ}
variable {U U' Y Y' F F' G G' : ℝ → ℝ → ℂ} {f g₀ h₀ : ℝ → ℂ}

def motionAt (χ : ℝ) (V V' w w' : ℂ) :=
  dot (coord χ V w) (coord χ V' w+coord χ V w')

lemma motion_eq (η χ c T Y Y' F F' t z) :
    LocalPDE.motion (span η) (Picard.reach η) (state η χ c T Y F t) (stateRate η χ c T Y Y' F F' t) z =
      (weight η c T t z)^2*(motionAt χ (Y t z) (Y' t z) (F t z) (F' t z)-
        c*(leak η c T t z)*‖coord χ (Y t z) (F t z)‖^2) := by
  unfold LocalPDE.motion state stateRate weight ψ motionAt dot
  rw [real_inner_smul_left,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  ring

lemma motion_split (a : Data) (h : w' = (diffusion a)*k+difference χ s V w-e) (V') :
    motionAt χ V V' w w' = workAt χ s V V' w e+current a χ V w k := by
  rw [motionAt,h,workAt,current]
  rw [← dot_add]
  congr 1
  unfold coord
  rw [← shear_add,← shear_add]
  congr 1
  ring

def equation (a : Data) (η χ s : ℝ) (V : ℂ) (f : ℝ → ℂ) (z : ℝ) (w' e : ℂ) :=
  w' = (diffusion a)*lap (η^2) f z+difference χ s V (f z)-e

end Stability
end DelayedHopf
