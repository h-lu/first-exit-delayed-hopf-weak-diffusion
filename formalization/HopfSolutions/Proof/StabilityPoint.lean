module

public import HopfSolutions.Proof.StabilityReaction

/-! Pointwise data required for the stability calculation. -/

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

structure Point (a : Data) (η χ M s : ℝ) (V V' w h e : ℂ) : Prop where
  valid : a.Valid
  small : η ∈ Ioc 0 1
  phase : |χ| ≤ Spin.angle a
  large : 1 ≤ M
  size : ‖V‖ ≤ M
  inverse : 1 ≤ M*‖V‖
  error : ‖w‖ ≤ M
  slope : ‖h‖ ≤ M*√η
  drift : |s-(plateau a η)| ≤ M*η
  intensity : |‖V‖^2-(plateau a η)| ≤ M*η
  motion : ‖V'-(Picard.speed χ (plateau a η))*V‖ ≤ M*η
  residual : ‖e‖ ≤ M*η^16

namespace Point
variable (p : (Point a η χ M s V V' w h e))
include p

lemma pos : 0 < M := zero_lt_one.trans_le p.large
lemma phase_le : |χ| ≤ 1 := Spin.angle_one p.phase
lemma distance : ‖w‖ ≤ 2*M*(‖coord χ V w‖) := coord_lower p.phase_le p.inverse w
lemma bounded : (‖coord χ V w‖) ≤ 2*M^2 := by
  apply (coord_le p.phase_le V w).trans
  rw [sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul p.size p.error (norm_nonneg _) p.pos.le) zero_le_two

lemma linear_le :
    ‖Stability.linear χ (plateau a η) s V V' w e‖ ≤ (6*M+2*M^2)*η*(‖coord χ V w‖)+M^2*η^16 := by
  have h₁ := p.pos
  have h₂ := p.small.1
  apply (norm_sub_le ..).trans
  apply (add_le_add (norm_add_le ..) le_rfl).trans
  have h₃ : ‖conj V*w‖ ≤ 2*(‖coord χ V w‖) := shear_lower p.phase_le _
  simp only [norm_mul,Complex.norm_conj] at h₃ ⊢
  apply (add_le_add (add_le_add
    (mul_le_mul (drift_le p.phase_le p.drift p.intensity) h₃ (by positivity) (by positivity))
    (mul_le_mul p.motion p.distance (norm_nonneg _) (by positivity)))
      (mul_le_mul p.size p.residual (norm_nonneg _) h₁.le)).trans_eq
  ring

end Point

end Stability
end DelayedHopf
