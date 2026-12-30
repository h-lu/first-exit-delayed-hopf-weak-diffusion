module
public import HopfStatements.Incident
public import HopfSolutions.Proof.TransferBasis

/-! Proof of the frozen Transfer target. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

/-- Low-frequency transfer before rapid growth, Proposition 5.1, Corollary 6.5,
Proposition 6.6, the q∗ bounds of Lemma 6.7 and the two-wave approximation (7.5).
The same d is used for cancellation order and the polynomial floor. -/
theorem transfer (a : Data) (ha : a.Valid) :
    ArcLaw ∧ ∃ (b : Setup) (χ₀ h₁ ρ₀ : ℝ) (d : ℕ),
      Ranges a χ₀ h₁ ρ₀ ∧ b.Valid a h₁ ∧ 0 < d ∧ Lattice a b.g₀ ∧
      NonlinearFlow a χ₀ ∧ Prepared a b χ₀ ∧ RealWaves a b χ₀ ∧ GrowthClock a b χ₀ ∧
      PhaseTest a b ∧ FiniteOrder a b χ₀ d ∧ SignalBounds a b χ₀ d := by
  obtain ⟨b,χ₀,B,⟨p⟩⟩ := Transfer.basis ha
  obtain ⟨d,C,hd,h⟩ := p.disks
  obtain ⟨δ,hδ,hc,ho,hs⟩ := h.exists
  exact ⟨Transfer.arc,b,δ,_,_,d,p.ranges hδ hc,p.setup,hd,p.q.lattice,
    DampingEnergy.nonlinearFlow ha δ,p.q.prepared_at hc,p.waves hc,Transfer.clock ha b δ,
    p.q.phase_test Transfer.arc,⟨C,ho⟩,hs⟩

end DelayedHopf
