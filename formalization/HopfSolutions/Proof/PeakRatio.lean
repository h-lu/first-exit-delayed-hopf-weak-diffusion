module

public import HopfSolutions.Proof.PeakMixed
public import HopfSolutions.Proof.LogSlope

/-! Pointwise and maximal logarithmic errors off the exceptional set. -/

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
local notation "Q₁" => (qStar a b η χ u Extraction.mixed)
local notation "Q₂" => (qStar a b η χ u Extraction.forced)
local notation "N₁" => (mEta a b η χ u Extraction.mixed)
local notation "N₂" => (mEta a b η χ u Extraction.forced)
local notation "S₁" => (Logistic.score a b η χ u Extraction.mixed)
local notation "S₂" => (Logistic.score a b η χ u Extraction.forced)
local notation "out" => (signal a b η χ u X)

lemma pair_control (hk : 0 < k) (h₁ : k ≤ ‖z₀‖) (h₂ : k ≤ ‖z₁‖)
    (hd : ‖z₀-z₁‖ ≤ K*η^(1/3:ℝ)) :
    z₀ ≠ 0 ∧ |‖z₁‖/‖z₀‖-1| ≤ K/k*η^(1/3:ℝ) ∧
    ∀ w : ℝ, 0 < w → 0 < w*‖z₀‖ ∧ 0 < w*‖z₁‖ ∧
      |Real.log (w*‖z₁‖) - Real.log (w*‖z₀‖)| ≤ K/k*η^(1/3:ℝ) := by
  have hx := hk.trans_le h₁
  have hy := hk.trans_le h₂
  have hg : |‖z₁‖-‖z₀‖| / k ≤ K/k*η^(1/3:ℝ) := by
    rw [div_mul_eq_mul_div,abs_sub_comm]
    exact div_le_div_of_nonneg_right ((abs_norm_sub_norm_le ..).trans hd) hk.le
  refine ⟨norm_pos_iff.mp hx,?_,fun w hw => ⟨mul_pos hw hx,mul_pos hw hy,?_⟩⟩
  · rw [div_sub_one hx.ne',abs_div,abs_of_pos hx]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) hk h₁).trans hg
  rw [Real.log_mul hw.ne' hy.ne',Real.log_mul hw.ne' hx.ne',add_sub_add_left_eq_sub]
  exact (Band.log_dist hk h₂ h₁).trans hg

lemma log_maximum (h₁ : Factor.Maximum a b η χ u .mixed)
    (h₂ : Factor.Maximum a b η χ u .forced)
    (hs : ∀ X ∈ sublevel a η b.g₀, 0 < S₁ X ∧ 0 < S₂ X ∧
      |Real.log (S₂ X)-Real.log (S₁ X)| ≤ ε) :
    |Real.log Q₂-Real.log Q₁| ≤ ε := by
  obtain ⟨X,hx,hX⟩ := h₁.1
  obtain ⟨Y,hy,hY⟩ := h₂.1
  change S₁ X = Q₁ at hX
  change S₂ Y = Q₂ at hY
  obtain ⟨_,h₃,h₄⟩ := hs _ hx
  obtain ⟨h₅,_,h₆⟩ := hs _ hy
  have h₇ := Real.log_le_log h₃ (show S₂ X ≤ Q₂ from h₂.2 ⟨X,hx,rfl⟩)
  have h₈ := Real.log_le_log h₅ (show S₁ Y ≤ Q₁ from h₁.2 ⟨Y,hy,rfl⟩)
  rw [hX] at h₄
  rw [hY] at h₆
  exact abs_le.mpr ⟨by linarith only [h₇,(abs_le.mp h₄).1],
    by linarith only [h₈,(abs_le.mp h₆).2]⟩

end Peak
end DelayedHopf
