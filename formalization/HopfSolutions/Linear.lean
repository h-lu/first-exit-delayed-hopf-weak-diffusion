module

public import HopfSolutions.Proof.LinearLaw

/-! Proof of the frozen Linear target. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

/-- Proposition 2.4, including the unique envelope root, (2.10) and (1.12). -/
theorem linearExits (a : Data) (ha : a.Valid) (j : Observer) (ρ : ℝ) (hρ : 0 < ρ) :
    LinearModes a ∧ LinearLaw a j ρ := by
  exact ⟨Band.linearModes ha, Band.linearLaw ha j hρ⟩

end DelayedHopf
