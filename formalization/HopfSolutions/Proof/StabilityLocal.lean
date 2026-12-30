module

public import HopfSolutions.Proof.StabilityMotion

/-! The time derivative of the weighted density minus a spatial divergence. -/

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

lemma local_identity (hc : c = (transportCost a M)) (he : equation a η χ s (Y t z) (F t) z (F' t z) e) :
    LocalPDE.motion (span η) (Picard.reach η) ((state η χ c T Y F) t) ((stateRate η χ c T Y Y' F F') t) z-
      divergence a η χ c T t (Y t) (F t) z =
      netWork a χ M s (weight η c T t z) (weightD η c T t z) (leak η c T t z) (Y t z) (Y' t z) (F t z) (LocalPDE.grad (η^2) (Y t) z) (LocalPDE.grad (η^2) (F t) z) e := by
  rw [motion_eq,motion_split a he,divergence,transport,changeRate,netWork,hc]
  ring

lemma local_bound (hc : c = (transportCost a M)) (he : equation a η χ s (Y t z) (F t) z (F' t z) e)
    (hp : Point a η χ M s (Y t z) (Y' t z) (F t z) (LocalPDE.grad (η^2) (Y t) z) e)
    (hε : decay (span η) (Picard.reach η) ≤ η^16) (hz : z ∈ Icc (-(Picard.reach η)) (Picard.reach η))
    (hw : ‖(F t z)‖ ≤ M*√η ∨ 1/2 ≤ (leak η c T t z)) :
    LocalPDE.motion (span η) (Picard.reach η) ((state η χ c T Y F) t) ((stateRate η χ c T Y Y' F F') t) z-
      divergence a η χ c T t (Y t) (F t) z ≤
      growthCost a M*η*LocalPDE.density (span η) (Picard.reach η) ((state η χ c T Y F) t) z+tailCost a M*η^31 := by
  rw [local_identity hc he,density_eq]
  exact hp.balance (weight_valid hp.small hε hz c T t) hw _

end Stability
end DelayedHopf
