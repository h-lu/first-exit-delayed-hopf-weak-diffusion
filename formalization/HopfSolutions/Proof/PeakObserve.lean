module

public import HopfSolutions.Proof.PeakLocate

/-! From a pointwise error estimate to strict bounds for the physical supremum. -/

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

lemma top_mono (ha : a.Valid) (he : 0 < η) (hq : 0 < Q₀) :
    Monotone U₀ := by
  intro x y hxy
  rw [Logistic.top_eq ha he hq,Logistic.top_eq ha he hq]
  exact Logistic.curve_mono (ha.plateau_pos he) (by positivity)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hxy he.le) ha.p_pos.le)) hq.le)

lemma square_level (hr : ρ ∈ Ioc 0 (√a.p)) (ha : a.Valid) : ρ^2 ∈ Ioc 0 a.p :=
  ⟨sq_pos_of_pos hr.1,(pow_le_pow_left₀ hr.1.le hr.2 2).trans_eq (Real.sq_sqrt ha.p_pos.le)⟩

lemma observe_bounds (ha : a.Valid) (he : 0 < η) (hρ : ρ ∈ Ioc 0 (√a.p))
    (hc : 0 < c) (hε : ε ∈ Ioc 0 1) (h₀ : ε*(1+c+1/a.B) < c)
    (hm : IsGreatest (Set.range (W₀ h)) (U₀ h))
    (hy : ∀ X, |‖u (S₀' h) X‖^2-W₀ h X| ≤ ε*(P₀-W₀ h X+η)) :
    (U₀ h ≤ z₀'-c*(P₀-z₀') → observe .peak u (S₀' h) < ρ) ∧
    (z₀'+c*(P₀-z₀') ≤ U₀ h → ρ ≤ observe .peak u (S₀' h)) := by
  have h₁ (X) := threshold_test (square_level hρ ha).2 ha he hc hε h₀ (hy X)
  constructor
  · intro h₂
    apply ((u (S₀' h)).norm_lt_iff hρ.1).mpr
    intro X
    have h₃ := (h₁ X).1 ((hm.2 ⟨X,rfl⟩).trans h₂)
    nlinarith only [h₃,hρ.1,norm_nonneg (u (S₀' h) X)]
  intro h₂
  obtain ⟨X,hx⟩ := hm.1
  have h₃ := (h₁ X).2 (h₂.trans hx.ge)
  have h₄ : ρ ≤ ‖u (S₀' h) X‖ := le_of_sq_le_sq h₃.le (norm_nonneg _)
  exact h₄.trans ((u (S₀' h)).norm_coe_le_norm X)

end Peak
end DelayedHopf
