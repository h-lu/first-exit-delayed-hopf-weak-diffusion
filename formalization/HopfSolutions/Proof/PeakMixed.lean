module

public import HopfSolutions.Proof.PeakCrossing

/-! Uniform peak law with the full plateau in the threshold displacement. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Peak

open Tracks Spectral Passage Growth
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X : Space} {u : Trajectory} {i : Channel} {j n : ℤ} {d m : ℕ} {S : Finset ℤ}
variable {P Q J W : Jet} {U V : ℝ → Jet} {I : Set ℝ} {f g : ℕ → ℂ}

open Fast Band
variable {T₁ ε δ H L₀ A₀ B₀ K₀ : ℝ} {ζ : ℂ} {F : Fast.System}
variable {Y Z : ℝ → Jet} {q : ℝ → ℂ}
variable {α β₀ γ e d₀ d₁ v₀ : ℝ} {ξ ζ₀ z₀ z₁ c₀ c₁ : ℂ}
variable {V₀ : Variations} {I₀ : Set ℝ} {S₀ : Finset ℤ}

open Amplify
variable {Z h h₀ g₀ C C₀ C₁ C₅ B₁ K₁ M₁ D₀ ρ₀ ι : ℝ}
variable {C₆ : Covers}

open Saturate
variable {H₀ L₁ Δ t₀ h₁ κ : ℝ}
variable {A₀' : Waves} {j₁ j₂ : ℕ}

theorem Approximation.refined (ha : a.Valid) (hb : b.Valid a h₁) (hl : ClockExists a)
    (hs : SignalBounds a b χ₀ d) (hf : Approximation a b χ₀) :
    RefinedPeak a b χ₀ .mixed := by
  intro ρ hρ δ hd
  obtain ⟨k,K,hk,_,hs⟩ := hs
  have hz := square_level hρ ha
  have hsl := slack_pos hz.1 (ratio ha hd).2
  obtain ⟨ε,_,he₁,he₂,h₀,_⟩ := tolerance ha hsl
  filter_upwards [eta_small,placement ha hb hl χ₀,side_small a hb.1 K (ρ^2) δ,
    (Logistic.plateau_tendsto a).eventually_le_const (ha.p_lt_one.trans_le one_le_two),
    hf (upper a (ρ^2)+δ) ε he₁,hs] with η he h₁ hh hp hg h₂ χ hc u hu
  obtain ⟨_,hm,hq,_,hlo,_,_⟩ := h₂ _ hc _ hu
  have hq' := (mul_pos hk (Real.rpow_pos_of_pos he.1 _)).trans_le hq
  have hbs := shift_bounds ha he.1 hp hz
  have hx := lower_side (h₁ _ hc) he.1 hh hlo hbs.1
  have hy := upper_side he.1 hbs.2 b χ u δ
  obtain ⟨_,hw,hf'⟩ := hg _ hc _ hu
  exact ⟨argument_pos ha he.1 hz,hq',crossing ha he.1 hρ hd hp hq' hm
    ⟨he₁,he₂⟩ h₀ hx hy hw hu.1 hf'⟩

end Peak
end DelayedHopf
