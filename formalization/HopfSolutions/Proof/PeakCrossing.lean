module

public import HopfSolutions.Proof.PeakObserve

/-! A genuine first hitting time between the two logarithmic displacements. -/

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
local notation "P₀" => (plateau a η)
local notation "N₀" => (mEta a b η χ u Extraction.mixed)
local notation "Q₀" => (qStar a b η χ u Extraction.mixed)
local notation "U₀" => (Logistic.top a b η χ u Extraction.mixed)
local notation "W₀" => (profile a b η χ u Extraction.mixed)
local notation "S₀'" => (stamp a η χ)
local notation "z₀'" => (ρ^2)
local notation "r₀" => (Real.exp (-2*a.p*δ))
local notation "x₀" => (levelTime a η N₀ z₀' (-δ))
local notation "y₀" => (levelTime a η N₀ z₀' δ)
local notation "p₀" => (peakPrediction a b η χ u Extraction.mixed ρ)
local notation "c₀'" => (slack z₀' r₀)

lemma ratio (ha : a.Valid) (hd : 0 < δ) : r₀ ∈ Ioo 0 1 :=
  ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (by linarith only [mul_pos ha.p_pos hd])⟩

lemma top_sides (ha : a.Valid) (he : 0 < η) (hρ : ρ ∈ Ioc 0 (√a.p))
    (hd : 0 < δ) (hu : P₀ ≤ 2) :
    U₀ x₀ ≤ z₀'-c₀'*(P₀-z₀') ∧ z₀'+c₀'*(P₀-z₀') ≤ U₀ y₀ := by
  have hz := square_level hρ ha
  rw [target_eq ha he hz,target_eq ha he hz,mul_neg,Real.exp_neg]
  exact separation hz.1 (hz.2.trans_lt (ha.plateau_gt he)) hu (ratio ha hd)

lemma crossing (ha : a.Valid) (he : 0 < η) (hρ : ρ ∈ Ioc 0 (√a.p))
    (hd : 0 < δ) (hu : P₀ ≤ 2) (hq : 0 < Q₀)
    (hm : Factor.Maximum a b η χ u .mixed)
    (hε : ε ∈ Ioc 0 1) (h₀ : ε*(1+c₀'+1/a.B) < c₀')
    (hx : 0 < S₀' x₀) (hy : S₀' y₀ ≤ s) (hs : s ∈ a.window)
    (hc : ContinuousOn u a.window)
    (hf : ∀ h, S₀' h ∈ Icc (-a.T) s → ∀ X,
      |‖u (S₀' h) X‖^2-W₀ h X| ≤ ε*(P₀-W₀ h X+η)) :
    ∃ t, First a .peak u ρ t ∧ |t-p₀| ≤ δ*eps η := by
  have hz := square_level hρ ha
  have hp := slack_pos hz.1 (ratio ha hd).2
  have hv := (stamp_order he a χ).monotone
  have hxy : S₀' x₀ ≤ S₀' y₀ := hv ((levelTime_mono he ..).monotone (by linarith))
  have h₁ := (neg_nonpos.mpr ha.T_pos.le).trans hx.le
  have h₂ := top_sides (b := b) (χ := χ) (u := u) ha he hρ hd hu
  have hg (h) (ht : S₀' h ∈ Icc (-a.T) s) :=
    observe_bounds ha he hρ hp hε h₀ (Logistic.maximum ha he hm hq h) (hf h ht)
  have he₁ : ∀ t ∈ Icc 0 (S₀' x₀), observe .peak u t < ρ := by
    intro t ht
    obtain ⟨h,rfl⟩ := stamp_surj he a χ t
    have hh := (stamp_order he a χ).le_iff_le.mp ht.2
    exact (hg h ⟨(neg_nonpos.mpr ha.T_pos.le).trans ht.1,ht.2.trans (hxy.trans hy)⟩).1
      ((top_mono ha he hq hh).trans h₂.1)
  have he₂ := (hg y₀ ⟨h₁.trans hxy,hy⟩).2 h₂.2
  obtain ⟨t,ht,ht₁,ht₂⟩ := First.bracket ha hc hx.le hxy ⟨h₁.trans hxy,hy.trans hs.2⟩ he₁ he₂
  rw [predict] at ht₁ ht₂
  exact ⟨t,ht,abs_le.mpr ⟨by linarith only [ht₁],by linarith only [ht₂]⟩⟩

end Peak
end DelayedHopf
