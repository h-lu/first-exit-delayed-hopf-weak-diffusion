module

public import HopfSolutions.Proof.ExitComplete

/-! Proof of the frozen Leading target. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

/-- Theorem 1.1, the normalization of (1.2), and the comparison on each common range
of levels (pp. 1–3). Positive thresholds are fixed before the sweep rate tends to zero. -/
theorem nonlinearExits (a : Data) (ha : a.Valid) :
    Rescaling a ∧ ∃ χ₀ h₁ ρ₀, LeadingLaws a χ₀ h₁ ρ₀ ∧
      (∀ ρ ∈ Ioc 0 (Real.sqrt a.p), Advance a χ₀ .peak ρ) ∧
      (∀ ρ ∈ Ioc 0 ρ₀, Advance a χ₀ .rms ρ) := by
  obtain ⟨b,χ₀,h₁,ρ₀,v,d,C,V,p⟩ := Exit.joint ha
  exact ⟨rescaling ha,χ₀,h₁,ρ₀,p.leading,Invert.advances ha p.leading⟩

end DelayedHopf
