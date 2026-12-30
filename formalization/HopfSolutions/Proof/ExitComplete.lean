module

public import HopfSolutions.Proof.StabilityLasting

/-! Common parameter choices for the saturation, leading and refined exit theorems. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Exit

theorem joint {a : Data} (ha : a.Valid) : ∃ b χ₀ h₁ ρ₀ v d J V, Joint a b χ₀ h₁ ρ₀ v d J V := by
  obtain ⟨b,χ₀,v,d,J,V,q⟩ := base ha
  obtain ⟨h,hp,h₀⟩ := Stability.persistence q
  obtain ⟨h₁,ρ₀,p⟩ := q.joint hp h₀
  exact ⟨b,χ₀,h₁,ρ₀,v,d,J,V,p⟩

end Exit
end DelayedHopf
