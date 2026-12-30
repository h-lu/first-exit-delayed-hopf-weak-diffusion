module

public import HopfSolutions.Proof.PatchRapid

/-! A common tolerance for initial truncation, the local equation and spatial localization. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Patch

open Tracks Spectral Passage Growth
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X : Space} {u : Trajectory} {i : Channel} {j n : ℤ} {d m : ℕ} {S : Finset ℤ}
variable {P Q J W : Jet} {U V : ℝ → Jet} {I : Set ℝ} {f g : ℕ → ℂ}

open Fast Band
variable {T₁ ε δ H L₀ A₀ B₀ K₀ : ℝ} {ζ : ℂ} {F : Fast.System}
variable {Y Z : ℝ → Jet} {q : ℝ → ℂ}
variable {α β₀ γ e d₀ d₁ v₀ : ℝ} {ξ ζ₀ z₀ z₁ c₀ c₁ : ℂ}
variable {V₀ : Variations} {I₀ : Set ℝ} {S₀ : Finset ℤ}

open Rebuild
variable {Z R₀ ξ₀ h h₀ g₀ C C₀ C₁ B₁ K₁ : ℝ} {N₀ : ℤ}
variable {F₁ F₂ : ℕ → ℤ → ℂ} {p₁ p₂ : ℤ → ℂ}

def price (a : Data) (K A : ℝ) := 2*K + (K*A^3 + |charge a 1 A|)

lemma price_nn (hk : 0 ≤ K) (hA : 0 ≤ A) (a) : 0 ≤ price a K A := by
  unfold price
  positivity

lemma limit_pos (η) : 0 < limit η := by unfold limit; positivity

lemma base (hb : 0 ≤ B) (η) :
    0 < noise B η ∧ LocalPDE.decay (η^2) (width η/4) ≤ noise B η := by
  have he := LocalPDE.decay_pos (η^2) (width η/4)
  exact ⟨by unfold noise; positivity,
    le_add_of_nonneg_left (add_nonneg (by positivity) (Real.exp_pos _).le)⟩

lemma first_le (he : η ≤ 1) (hk : 0 ≤ K) (hA : 0 ≤ A) (a) :
    K*√η/limit η + (K*√η*(1/2)^smallDegree η + Real.exp (-1/η)) ≤
      noise (price a K A) η := by
  rw [limit,one_div,div_inv_eq_mul,noise]
  apply le_trans _ (le_add_of_nonneg_right (LocalPDE.decay_pos ..).le)
  have ht : K*√η ≤ K := mul_le_of_le_one_right hk (Real.sqrt_le_one.mpr he)
  have h₁ : K*√η+K*√η ≤ price a K A := by
    unfold price
    linarith only [ht,show 0 ≤ K*A^3+|charge a 1 A| by positivity]
  rw [← add_assoc,← add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right h₁ (by positivity)) le_rfl

lemma equation_le (hk : 0 ≤ K) (A : ℝ) (a η) :
    K*A^3/limit η + charge a 1 A*(1/2)^smallDegree η ≤ noise (price a K A) η := by
  rw [limit,one_div,div_inv_eq_mul,← add_mul,noise]
  apply le_trans _ (le_add_of_nonneg_right (LocalPDE.decay_pos ..).le)
  apply le_trans _ (le_add_of_nonneg_right (Real.exp_pos _).le)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold price
  linarith only [hk,le_abs_self (charge a 1 A)]

end Patch
end DelayedHopf
