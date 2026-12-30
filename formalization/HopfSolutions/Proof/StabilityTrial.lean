module

public import HopfSolutions.Proof.StabilityLocal

/-! Data for one local comparison up to a specified terminal time. -/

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

structure Trial (a : Data) (η χ M T : ℝ) (Y Y' F F' : ℝ → ℝ → ℂ) : Prop where
  valid : a.Valid
  small : η ∈ Ioc 0 1
  phase : |χ| ≤ 1
  large : 1 ≤ M
  horizon : T ∈ life η
  edge : decay (span η) (Picard.reach η) ≤ η^16
  range : (Picard.reach η) ≤ 1
  reference : LocalPDE.Path 0 (1/η) (Picard.reach η) M Y Y'
  difference : LocalPDE.Path 0 (1/η) (Picard.reach η) M F F'
  start : ∀ z ∈ Icc (-(Picard.reach η)) (Picard.reach η), ‖F 0 z‖ ≤ M*η^16
  localData : ∀ t ∈ Icc 0 T, ∀ z ∈ Icc (-(Picard.reach η)) (Picard.reach η),
    ∃ s e, (t ∈ Ioo 0 T → equation a η χ s (Y t z) (F t) z (F' t z) e) ∧
      Point a η χ M s (Y t z) (Y' t z) (F t z) (LocalPDE.grad (η^2) (Y t) z) e ∧
      (‖(F t z)‖ ≤ M*√η ∨ 1/2 ≤ leak η (transportCost a M) T t z)

def energy (a : Data) (η χ M T : ℝ) (Y F : ℝ → ℝ → ℂ) (t : ℝ) :=
  LocalPDE.mass (span η) (Picard.reach η) ((state η χ (transportCost a M) T Y F) t)

namespace Trial
variable (p : (Trial a η χ M T Y Y' F F'))
include p

lemma pos : 0 < M := zero_lt_one.trans_le p.large
lemma reach : 0 < (Picard.reach η) := reach_pos p.small.1

lemma path : LocalPDE.Path 0 (1/η) (Picard.reach η) (2*M*M) (state η χ (transportCost a M) T Y F) (stateRate η χ (transportCost a M) T Y Y' F F') :=
  state_path p.phase p.reference p.difference (transportCost a M) T

lemma continuous : ContinuousOn (energy a η χ M T Y F) (Icc 0 T) :=
  (p.path.continuous p.reach.le _).mono (Icc_subset_Icc_right p.horizon.2)

lemma inside (ht : t ∈ Ioo 0 T) : t ∈ Ioo 0 (1/η) :=
  ⟨ht.1,ht.2.trans_le p.horizon.2⟩

lemma energy_deriv (ht : t ∈ Ioo 0 T) :
    HasDerivAt (energy a η χ M T Y F) (2*LocalPDE.work (span η) (Picard.reach η) ((state η χ (transportCost a M) T Y F) t) ((stateRate η χ (transportCost a M) T Y Y' F F') t)) t :=
  p.path.mass_deriv p.reach.le (p.inside ht) _

end Trial

end Stability
end DelayedHopf
