module

public import HopfSolutions.Proof.ExitComplete

/-! Proof of the frozen Saturation target. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

/-- The same polynomial and disk data govern the usable points, amplification of
the free component, persistence on the real axis and the full integral error.
All estimates concern the given initial value problem. -/
theorem saturation (a : Data) (ha : a.Valid) :
    ArcLaw ∧ ∃ (b : Setup) (χ₀ h₁ ρ₀ v : ℝ) (d : ℕ) (C : Covers) (V : Variations),
      Ranges a χ₀ h₁ ρ₀ ∧ b.Valid a h₁ ∧ 0 < d ∧ 0 < v ∧ v < Real.sqrt a.p / 10 ∧
      Lattice a b.g₀ ∧ NonlinearFlow a χ₀ ∧ Prepared a b χ₀ ∧ SignalBounds a b χ₀ d ∧
      OrderWith a b χ₀ d C ∧ VariationLaw a b χ₀ V ∧ TwoScales a b χ₀ d C V ∧
      RealWaves a b χ₀ ∧ GrowthClock a b χ₀ ∧ PointComparison a b χ₀ h₁ v C V ∧
      Persistence a b χ₀ h₁ v C ∧ PeakWindow a b χ₀ ∧ IntegralComparison a b χ₀ h₁ C := by
  obtain ⟨b,χ₀,h₁,ρ₀,v,d,C,V,p⟩ := Exit.joint ha
  exact ⟨Transfer.arc,b,χ₀,h₁,ρ₀,v,d,C,V,p.range,p.validAt,p.order,p.threshold.1,
    p.threshold.2,p.clock,p.flow,p.prepared,p.signal,p.cover,p.variation,p.scales,p.waves,
    Transfer.clock ha b χ₀,p.point,p.persistent,p.window,p.integral⟩

end DelayedHopf
