module

public import HopfStatements.Core

/-! Here the norm in the flow bound uses the same compactness witness as the peak
observable. The estimates in namespace `Initial` give the same flow bound. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

attribute [local instance] Data.Valid._proof_1 observe._proof_1

/-- Uniform solvability and boundedness of the dissipative solution through p+1. -/
def NonlinearFlow (a : Data) (χ₀ : ℝ) : Prop :=
  ∃ K > (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ χ : ℝ, |χ| ≤ χ₀ →
    WellPosed a η (-beta χ) ∧ ∀ u, Mild a η (-beta χ) u → ∀ s ∈ a.window, ‖u s‖ ≤ K

/-- All conclusions of Theorem 1.1 for the same constants. -/
def LeadingLaws (a : Data) (χ₀ h₁ ρ₀ : ℝ) : Prop :=
  Ranges a χ₀ h₁ ρ₀ ∧ ClockExists a ∧ NonlinearFlow a χ₀ ∧
  (∀ ρ ∈ Ioc 0 (Real.sqrt a.p), PeakLaw a χ₀ ρ) ∧
  DistributionBounds a h₁ ρ₀ ∧ DistributionLaw a χ₀ h₁ ∧
  (∀ ρ ∈ Ioc 0 ρ₀, BulkLaw a χ₀ h₁ ρ)

end DelayedHopf
