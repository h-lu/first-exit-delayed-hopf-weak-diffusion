module
public import HopfStatements.Arc
public import HopfSolutions.Proof.ArcBound

/-! Proof of the frozen Arc target. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

/-- (5.15), Lemma 5.7 and the noncancellation criterion of Proposition 5.8.
Inputs of the limiting system have h ≠ 0 and |k/h| = exp(πp). -/
theorem diffusionArc :
    ArcLaw ∧ ∀ p ∈ Ioo (0 : ℝ) 1, p ∉ exceptional →
      ∀ h k : ℂ, h ≠ 0 → ‖k / h‖ = Real.exp (π * p) → h * ell₁ p + k * ell₂ p ≠ 0 := by
  exact ⟨Arc.law_of_bound Enclosure.arc_bound,fun _ hp hn => Arc.noncancel hp hn⟩

end DelayedHopf
