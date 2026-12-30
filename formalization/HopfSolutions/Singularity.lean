module

public import HopfSolutions.Proof.PolarLaw
public import HopfSolutions.Proof.Lattice

/-! Proof of the frozen Singularity target. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

/-- The incoming carriers saturate on the real axis. The product time locates
the complex singularities, (3.2) gives both leading singular terms and the third
harmonics give the coefficient in (1.13) and the corrector used in (3.6). -/
theorem carrierSingularity (a : Data) (ha : a.Valid) :
    ∃ χ₀ g₀ : ℝ, 0 < χ₀ ∧ Lattice a g₀ ∧ PolarLaw a χ₀ g₀ ∧
      (∀ χ : ℝ, |χ| ≤ χ₀ →
        2 * (resonant a χ).re = gammaShift a χ ∧ ∃! v, Corrector a χ v) ∧
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ χ : ℝ, |χ| ≤ χ₀ → SingularityLaw a η χ := by
  obtain ⟨g,hg⟩ := Geometry.lattice ha
  have h : 0 < (1:ℝ) := zero_lt_one
  exact ⟨1,g,h,hg,Sector.polarLaw ha hg h,fun χ _ => ⟨resonant_eq a χ,corrector_unique a χ⟩,
    Eventually.of_forall fun η χ _ => Slit.singularityLaw ha η χ⟩

end DelayedHopf
