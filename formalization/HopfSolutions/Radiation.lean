module
public import HopfStatements.Incident
public import HopfSolutions.Proof.SendSetup
public import HopfSolutions.Proof.ArcBound

/-! Proof of the frozen Radiation target. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

/-- Half-plane limit, outgoing coefficient and its exact normalization under
the inverse Laplace transform, (5.3)–(5.10), (5.17) and Proposition 5.8. -/
theorem outgoingSignal (a : Data) (ha : a.Valid) :
    ArcLaw ∧ ∃ (b : Setup) (χ₀ h₁ ρ₀ : ℝ),
      Ranges a χ₀ h₁ ρ₀ ∧ b.Valid a h₁ ∧ Lattice a b.g₀ ∧ NonlinearFlow a χ₀ ∧
      RadiationLaw a b χ₀ := by
  have law := Arc.law_of_bound Enclosure.arc_bound
  exact ⟨law,Emission.realization ha law⟩

end DelayedHopf
