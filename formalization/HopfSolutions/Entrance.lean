module
public import HopfStatements.Incident
public import HopfSolutions.Proof.BandIndices
public import HopfSolutions.Proof.Lattice
public import HopfSolutions.Proof.PDEBarrier
public import HopfSolutions.Proof.NonlinearEntrance

/-! Proof of the frozen Entrance target. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

/-- Lattice concentration (2.3), Lemma 2.1 and the complex entrance in both
experiments, Proposition 2.2. One phase range works for every fixed section margin. -/
theorem incidentBands (a : Data) (ha : a.Valid) :
    GaussianBands a ∧ ∃ χ₀ g₀ : ℝ, 0 < χ₀ ∧ Lattice a g₀ ∧
      NonlinearFlow a χ₀ ∧ EntranceLaw a χ₀ := by
  obtain ⟨g₀,hg⟩ := Geometry.lattice ha
  exact ⟨Band.gaussianBands ha,1,g₀,zero_lt_one,hg,DampingEnergy.nonlinearFlow ha 1,
    Late.entranceLaw ha⟩

end DelayedHopf
