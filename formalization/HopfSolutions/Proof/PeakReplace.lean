module

public import HopfSolutions.Proof.PeakRatio

/-! Uniform control of the maximizing displacement for the forced coefficient. -/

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

def Ratios (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (K : ℝ) :=
  ∀ X ∈ sublevel a η b.g₀,
    let z := signal a b η χ u X
    z.1 ≠ 0 ∧ |‖z.2‖ / ‖z.1‖ - 1| ≤ K * η^(1/3:ℝ)

lemma logarithms (ha : a.Valid) (hn : a.p ∉ exceptional)
    (hs : SignalBounds a b χ₀ d) :
    ∃ K > (0:ℝ), ∀ δ > (0:ℝ), Uniform a χ₀ fun η χ u =>
      Ratios a b η χ u K ∧
      |mEta a b η χ u .forced - mEta a b η χ u .mixed| ≤ δ ∧
      0 < qStar a b η χ u .forced := by
  obtain ⟨k,K,hk,hK,hs⟩ := hs
  have hp := ha.p_pos
  refine ⟨K/k,by positivity,fun δ hd => ?_⟩
  filter_upwards [hs,(Logistic.scale_mul (by norm_num : (0:ℝ) < 1/3) (K/k)).eventually_le_const
    (mul_pos hd hp)] with η h hh χ hc u hu
  obtain ⟨hz,h₁,_,_,_,_,h₂⟩ := h _ hc _ hu
  obtain ⟨_,h₃,h₄,_⟩ := h₂ hn
  have hg (X) (hx : X ∈ sublevel a η b.g₀) := by
    obtain ⟨_,_,h₅,h₆⟩ := hz _ hx
    exact pair_control hk (h₆ hn).2 (h₆ hn).1 h₅
  refine ⟨fun X hx => ⟨(hg X hx).1,(hg X hx).2.1⟩,?_,hk.trans_le h₄⟩
  rw [mEta,mEta,← sub_div,neg_sub_neg,abs_div,abs_of_pos hp,abs_sub_comm]
  apply (div_le_iff₀ hp).mpr
  apply le_trans _ hh
  apply log_maximum h₁ h₃
  intro X hx
  simp only [Logistic.score,amplitude,← mul_assoc]
  exact (hg _ hx).2.2 _ (mul_pos (Real.exp_pos _) (Real.exp_pos _))

lemma predict_dist (he : 0 < η) (hm : |N₂-N₁| ≤ δ) (ρ) :
    |peakPrediction a b η χ u .mixed ρ - peakPrediction a b η χ u .forced ρ| ≤
      δ * eps η := by
  rw [peakPrediction,peakPrediction,add_sub_add_left_eq_sub,← mul_sub,
    sub_sub_sub_cancel_right,abs_mul,abs_of_pos (by unfold eps; positivity : 0 < eps η),
    abs_sub_comm,mul_comm δ]
  exact mul_le_mul_of_nonneg_left hm (by unfold eps; positivity)

theorem forced (ha : a.Valid) (hn : a.p ∉ exceptional) (hs : SignalBounds a b χ₀ d)
    (hf : RefinedPeak a b χ₀ .mixed) : RefinedPeak a b χ₀ .forced := by
  obtain ⟨_,_,hg⟩ := logarithms ha hn hs
  intro ρ hρ δ hd
  filter_upwards [eta_small,hf ρ hρ (δ/2) (half_pos hd),hg (δ/2) (half_pos hd)] with
    η he h₁ h₂ χ hc u hu
  obtain ⟨ha',_,s,hf',ht⟩ := h₁ _ hc _ hu
  obtain ⟨_,hm,hq⟩ := h₂ _ hc _ hu
  exact ⟨ha',hq,s,hf', (abs_sub_le _ _ _).trans ((add_le_add ht (predict_dist he.1 hm ρ)).trans
    (by exact le_of_eq (by ring)))⟩

end Peak
end DelayedHopf
