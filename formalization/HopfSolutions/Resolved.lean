module

public import HopfSolutions.Proof.ExitComplete

/-! Proof of the frozen Resolved target. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

/-- Theorem 8.1. The same choices work for both observations, every stated fixed
level, both kinds of amplitude when allowed, and all sufficiently small phases.
The clocks, constructed amplitudes, arc facts and actual solutions are conclusions. -/
theorem refinedExits (a : Data) (ha : a.Valid) :
    ArcLaw ∧ ∃ (b : Setup) (χ₀ h₁ ρ₀ : ℝ),
      LeadingLaws a χ₀ h₁ ρ₀ ∧ b.Valid a h₁ ∧ Lattice a b.g₀ ∧ Prepared a b χ₀ ∧
      (∃ d : ℕ, 0 < d ∧ SignalBounds a b χ₀ d) ∧
      MassComparison a b χ₀ h₁ ∧
      RefinedPeak a b χ₀ .mixed ∧ RefinedBulk a b χ₀ h₁ ρ₀ .mixed ∧
      (a.p ∉ exceptional →
        Replacement a b χ₀ h₁ ∧ RefinedPeak a b χ₀ .forced ∧
        RefinedBulk a b χ₀ h₁ ρ₀ .forced ∧ OrdinaryPeaks a χ₀) ∧
      NoEarlyLargePeak a χ₀ h₁ := by
  obtain ⟨b,χ₀,h₁,ρ₀,v,d,C,V,p⟩ := Exit.joint ha
  refine ⟨Transfer.arc,b,χ₀,h₁,ρ₀,p.leading,p.validAt,p.clock,p.prepared,
    ⟨d,p.order,p.signal⟩,p.comparison,p.peak,p.refined.1,fun hn => ?_,p.exclude⟩
  have hr := p.replace hn
  exact ⟨hr,Peak.forced ha hn p.signal p.peak,p.refined.2 hr,
    Peak.ordinary ha hn p.signal p.peak⟩

end DelayedHopf
