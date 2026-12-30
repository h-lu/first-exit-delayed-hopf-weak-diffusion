module

public import HopfSolutions.Proof.StabilityPoint

/-! Production by the reaction and the forcing error in the weighted energy identity. -/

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

def reactionRate (M : ℝ) := 12*M+4*M^2+1

def workAt (χ s : ℝ) (V V' w e : ℂ) :=
  dot (coord χ V w) (shear χ (conj V'*w+conj V*(difference χ s V w-e)))

lemma Point.linear_work (p : (Point a η χ M s V V' w h e)) :
    dot (coord χ V w) (shear χ (linear χ (plateau a η) s V V' w e)) ≤
      reactionRate M*η*(‖coord χ V w‖)^2+M^4*η^31 := by
  apply (dot_le ..).trans
  apply (mul_le_mul_of_nonneg_left ((shear_le p.phase_le _).trans
    (mul_le_mul_of_nonneg_left p.linear_le zero_le_two)) (norm_nonneg _)).trans
  unfold reactionRate
  linarith only [mul_nonneg p.small.1.le (sq_nonneg ((‖coord χ V w‖)-M^2*η^15))]

lemma Point.reaction_work (p : (Point a η χ M s V V' w h e)) :
    workAt χ s V V' w e ≤
      (reactionRate M*η+164*‖w‖^2)*(‖coord χ V w‖)^2+M^4*η^31 := by
  rw [workAt,reaction_id χ (plateau a η),shear_sub,dot_sub]
  linarith only [p.linear_work,nonlinear_le p.phase_le V w]

end Stability
end DelayedHopf
