module

public import HopfSolutions.Proof.AmpSmall

/-! Seed allowances that apply both to usable sites and to very small signals in the peak window. -/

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

structure Drive (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (X : Space)
    (V₀ : Variations) (M α A T : ℝ) : Prop where
  pos : 0 < A
  lower : ‖(signal a b η χ u X).1‖ ≤ A
  tail : V₀ η χ u X ≤ M*η^α*A
  start : (η^(8/3:ℝ)*A)^2 ≤ η^α
  time : T ∈ Icc 0 (terminal η)
  stop : Logistic.ray a.p (η^(8/3:ℝ)*A) T ≤ 1

namespace Input
variable (h : Input a b η χ u X V₀ K P V)
include h

lemma kp : 0 < K := zero_lt_one.trans_le h.size
lemma sqrt_le : √η ≤ 1 := Real.sqrt_le_one.mpr h.small.2

lemma start_loss (hm : Scale a K M α η) (hh : Drive a b η χ u X V₀ M α A T) :
    lossBound a.p C₀ √η T (fee a M*η^α) ≤ factorCost a K M*η^α := by
  have he := h.small.1
  have hp := h.valid.p_pos
  have hv := (mul_le_mul_of_nonneg_left hh.time.2 (Real.sqrt_nonneg _)).trans hm.short
  have hw := mul_le_mul_of_nonneg_left hv (growth_pos h.kp).le
  rw [lossBound,factorCost]
  linarith only [mul_le_mul_of_nonneg_right hw (charge_pos a.p C₀).le]

lemma starts (hm : Scale a K M α η) (hh : Drive a b η χ u X V₀ M α A T) :
    Interval a.p C₀ √η x₀ T := by
  have he := h.small.1
  have ha := hh.pos
  exact ⟨h.valid.p_pos,growth_pos h.kp,⟨Real.sqrt_nonneg _,h.sqrt_le⟩,by positivity,
    hh.time.1,hh.stop,((mul_le_mul_of_nonneg_left hh.time.2 (Real.sqrt_nonneg _)).trans
      hm.short).trans (Real.rpow_le_one he.le h.small.2 hm.exponent.1.le)⟩

lemma radial (hm : Scale a K M α η) (ht : t ∈ Icc 0 T₀) :
    |Logistic.defect a.p P₀ (s₁ t) (‖Z₂ t‖^2)| ≤ A₁ := by
  have he := h.small.1
  have hp := h.valid.plateau_pos he
  have ht' : t ≤ 2/η := by
    rw [le_div_iff₀ he,mul_comm]
    exact (mul_le_mul_of_nonneg_left ht.2 he.le).trans (hm.time.trans one_le_two)
  have hx := (h.clock _ ⟨ht.1,ht'⟩).2
  have hw : ‖Z₂ t‖^2 ≤ P₀ := by
    rw [Logistic.model_sq hp]
    exact (Logistic.curve_upper hp _).le
  rw [Logistic.defect]
  apply (abs_add_le ..).trans
  rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (h.valid.plateau_gt he).le)
    (sub_nonneg.mpr ((div_le_one hp).mpr hw)))]
  have h₁ := mul_le_of_le_one_right (sub_nonneg.mpr (h.valid.plateau_gt he).le)
    (sub_le_self 1 (div_nonneg (sq_nonneg ‖Z₂ t‖) hp.le))
  have h₂ : η^2 ≤ η := by nlinarith only [he,h.small.2]
  have h₃ : P₀ - a.p = a.B*η := by rw [plateau,add_sub_cancel_left]
  linarith only [h₁,h₃,hx,hm.radial,mul_le_mul_of_nonneg_left h₂ h.kp.le]
end Input

end Amplify
end DelayedHopf
