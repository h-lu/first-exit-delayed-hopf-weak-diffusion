module

public import HopfStatements.Frequencies

/-! The third harmonic has its own normalization by 8, independently of the band profile. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

/-- Coefficient of the leading third harmonic, (3.3). -/
def third (a : Data) (χ : ℝ) : ℂ := -beta χ / (8 * a.Λ)

end DelayedHopf
