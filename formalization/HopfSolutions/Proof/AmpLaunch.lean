module

public import HopfSolutions.Proof.AmpDrive

/-! From the frozen signal and both nonconstant polynomial tails to the initial bootstrap. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Amplify

open Tracks Spectral Passage Growth
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X : Space} {u : Trajectory} {i : Channel} {j n : ℤ} {d m : ℕ} {S : Finset ℤ}
variable {P Q J W : Jet} {U V : ℝ → Jet} {I : Set ℝ} {f g : ℕ → ℂ}

open Fast Band
variable {T₁ ε δ H L₀ A₀ B₀ K₀ : ℝ} {ζ : ℂ} {F : Fast.System}
variable {Y Z : ℝ → Jet} {q : ℝ → ℂ}

open Emission Completion
variable {h₀ g₀ : ℝ} {d₀ : UniformData a χ₀ h₀ g₀} {V₀ : Variations}
local notation "m₁" => (smallDegree η)
local notation "r₁" => (Fast.width η)
local notation "T₀" => (Fast.terminal η)
local notation "F₀" => (Fast.actual a b η χ X)
local notation "P₁" => (Fast.selected a b η χ u X)
local notation "S₁" => (Fast.solution a b η χ u X)
local notation "s₁" => (fromVertex a b η χ X)
local notation "s₂" => (Fast.tip a b η χ X)
local notation "P₀" => (plateau a η)
local notation "a₁" => (η^(8/3:ℝ))
local notation "ζ₁" => (((η^(8/3:ℝ):ℝ):ℂ) * Prod.fst (signal a b η χ u X))
local notation "V₂" => (V₀ η χ u X)
local notation "X₀" => (X ∈ sublevel a η b.g₀)
local notation "C₀" => (growthCost K)
local notation "x₀" => (a₁ * A)
local notation "A₁" => (K*Real.sqrt η)
local notation "s₀'" => (s₁ 0)

variable {α : ℝ}
local notation "Z₁" => (origin a b η χ u X)
local notation "Z₂" => (Logistic.model a.p P₀ χ Z₁)
local notation "V₃" => (fun t => single (Z₂ t))
local notation "w₁" => (Logistic.ray a.p x₀)

namespace Input
variable (h : Input a b η χ u X V₀ K P V)
include h

lemma origin_le (hh : Drive a b η χ u X V₀ M α A T) : ‖Z₁‖ ≤ x₀ := by
  rw [origin_norm h.small.1]
  exact mul_le_mul_of_nonneg_left hh.lower (Real.rpow_pos_of_pos h.small.1 _).le

lemma adjustment (hh : Drive a b η χ u X V₀ M α A T) :
    ‖Z₁-Z₂ 0‖ ≤ (η^α*x₀)/a.p := by
  have hp := h.valid.plateau_pos h.small.1
  have hx := h.origin_le hh
  apply (Logistic.init_gap hp _ _ _).trans
  rw [pow_succ]
  exact div_le_div₀
    (mul_nonneg (Real.rpow_pos_of_pos h.small.1 _).le ((norm_nonneg _).trans hx))
    (mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) hx 2).trans hh.start) hx (norm_nonneg _)
      (Real.rpow_pos_of_pos h.small.1 _).le)
    h.valid.p_pos (h.valid.plateau_gt h.small.1).le

lemma deviation (hh : Drive a b η χ u X V₀ M α A T) (hs : 0 ∈ S) :
    total S m₁ r₁ (P - V 0 - single (Z₂ 0)) ≤ (fee a M*η^α)*x₀ := by
  have he := h.small.1
  have hx := initial_eq he h.real h.stable h.read h.mixed.solves hs
  rw [h.change] at hx
  rw [show P - V 0 - single (Z₂ 0) = P - V 0 - single Z₁ + single (Z₁-Z₂ 0) by
    rw [← single_sub]; abel]
  apply (total_add h.mixed.radius.le S m₁ _ _).trans
  rw [hx]
  have ht := mul_le_mul_of_nonneg_left hh.tail (Real.rpow_pos_of_pos he (8/3:ℝ)).le
  have hb := total_bound ((single_budget m₁ r₁ _).le (h.adjustment hh)).bound S
  apply (add_le_add ht hb).trans_eq
  unfold fee
  ring

theorem launch (hm : Scale a K M α η) (hh : Drive a b η χ u X V₀ M α A T) (R : ℝ) :
    ∃ S, CoversRange S R ∧
      Start a b η χ X S m₁ r₁ K A₁ K (η^2*K) A₁ T P V Z₁ x₀ (fee a M*η^α) := by
  obtain ⟨L,hL,hv⟩ := h.moment
  have he := h.small.1
  have ha := hh.pos
  have hf := fee_pos h.valid hm.positive
  obtain ⟨S,hS,hs⟩ := cutoff h.mixed.radius.le hL hv R (by positivity : 0 < √η*x₀)
  refine ⟨S,hS,h.valid,he,h.kp,hS.zero,hh.time.2,h.mixed,h.heat,le_rfl,le_rfl,le_rfl,
    h.initial,fun t ht => hs t ⟨ht.1,ht.2.trans hh.time.2⟩,h.origin_le hh,
    h.starts hm hh,fun t ht => h.radial hm ⟨ht.1,ht.2.trans hh.time.2⟩,
    h.deviation hh hS.zero,by positivity,(h.start_loss hm hh).trans_lt hm.improve⟩

end Input

end Amplify
end DelayedHopf
