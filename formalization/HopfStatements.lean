module

public import HopfStatements.Incident
public import HopfStatements.Signal

/-!
# Delayed Hopf first exit

Collect the full original vocabulary for the convention checks. The proof modules
import the portions needed by their statements. For the exit theorems, the same
flow estimate uses the compactness witness from the peak observable.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

/-- All conclusions of Theorem 1.1 for the same constants. -/
def LeadingLaws (a : Data) (χ₀ h₁ ρ₀ : ℝ) : Prop :=
  Ranges a χ₀ h₁ ρ₀ ∧ ClockExists a ∧ NonlinearFlow a χ₀ ∧
  (∀ ρ ∈ Ioc 0 (Real.sqrt a.p), PeakLaw a χ₀ ρ) ∧
  DistributionBounds a h₁ ρ₀ ∧ DistributionLaw a χ₀ h₁ ∧
  (∀ ρ ∈ Ioc 0 ρ₀, BulkLaw a χ₀ h₁ ρ)

end DelayedHopf
