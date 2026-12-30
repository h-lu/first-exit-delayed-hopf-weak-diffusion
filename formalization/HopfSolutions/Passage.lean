module
public import HopfStatements.Incident
public import HopfSolutions.Proof.FinishUniform

/-! Proof of the frozen Passage target. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

/-- Proposition 4.1. Both triangles, all integer harmonics, the corrected carrier,
the defect of holomorphy and the exponentially accurate physical reconstruction.
The bounded phase interval is arbitrary here, as stated at the end of §4. -/
theorem complexPassage (a : Data) (ha : a.Valid) :
    (∀ X d, Summable (fun j : ℤ => (fhat a j : ℂ) * charTaylor X j d)) ∧
    ∀ χ₀ > (0 : ℝ), ∃ h₀ g₀ : ℝ, 0 < h₀ ∧ Lattice a g₀ ∧
      a.p * (h₀ + 2 * g₀) < a.Y / 2 ∧ NonlinearFlow a χ₀ ∧
      PolarLaw a χ₀ g₀ ∧ PassageLaw a χ₀ h₀ g₀ := by
  refine ⟨source_taylor ha,?_⟩
  intro χ₀ hχ
  obtain ⟨h,g,hm,hf,hp,_⟩ := Passage.preliminary ha hχ
  exact ⟨h,g,hm.left,hm.lattice,hm.width,hf,hp,Completion.law hm hχ⟩

end DelayedHopf
