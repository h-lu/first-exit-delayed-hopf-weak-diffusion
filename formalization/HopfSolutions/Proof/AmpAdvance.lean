module

public import HopfSolutions.Proof.AmpLaunch

/-! Projected amplification with a cutoff-independent error and a separate bound on the high modes. -/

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

def highCost (a : Data) (K : ℝ) := 2*K*charge a.p (growthCost K)
def price₀ (a : Data) (K M : ℝ) := 1+K+highCost a K+factorCost a K M

structure GrowthPhase (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (X : Space)
    (A α T K C : ℝ) (S : Finset ℤ) (U : ℝ → Jet) : Prop where
  size : ∀ t ∈ Icc 0 T, Budget (smallDegree η) (width η) (3+K) (U t)
  modes : ∀ t ∈ Icc 0 T, high S (smallDegree η) (width η) (U t) ≤ C*√η
  distance : ∀ t ∈ Icc 0 T,
    Budget (smallDegree η) (width η)
      (C*√η + C*η^α*Logistic.ray a.p (η^(8/3:ℝ)*A) t)
      (U t - single (Logistic.model a.p (plateau a η) χ (origin a b η χ u X) t))

namespace Input
variable (h : Input a b η χ u X V₀ K P V)
include h

lemma constant (hm : Scale a K M α η) :
    0 < price₀ a K M ∧ highCost a K ≤ price₀ a K M ∧
      1+K ≤ price₀ a K M ∧ factorCost a K M ≤ price₀ a K M := by
  have h₁ := h.kp
  have h₂ := factor_pos h.valid h₁ hm.positive
  have h₃ : 0 < highCost a K := mul_pos (by positivity) (charge_pos ..)
  unfold price₀
  constructor
  · positivity
  exact ⟨by linarith,by linarith,by linarith⟩

local notation "J₁" => (Start a b η χ X S m₁ r₁ K A₁ K (η^2*K) A₁ T P V Z₁ x₀ (fee a M*η^α))
local notation "C₁" => (price₀ a K M)

theorem advance (hm : Scale a K M α η) (hh : Drive a b η χ u X V₀ M α A T)
    (hs : J₁) (g₀ : Run a b η χ X S m₁ P T U) :
    GrowthPhase a b η χ u X A α T K C₁ S U := by
  obtain ⟨_,h₁,h₂,h₃⟩ := h.constant hm
  have he := h.small.1
  refine ⟨fun _ ht => hs.bounded le_rfl g₀ ht,?_,?_⟩
  · intro t ht
    have hu := hs.high_estimate ht.2 (g₀.restrict ht)
    exact hu.trans ((le_of_eq (by unfold highCost; ring :
      2*(K*√η)*charge a.p C₀ = highCost a K * √η)).trans
      (mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg _)))
  intro t ht
  have hd := (hs.cost le_rfl g₀ ht).add h.mixed.radius.le (hs.mixed ht)
  rw [show (U - V - V₃) t + V t = U t - single (Z₂ t) by
    simp only [Pi.sub_apply]; abel] at hd
  have hw := (hs.window.ray_pos t).le
  have hw' := (hs.window.range ht).1.trans (hs.window.range ht).2
  have h₄ := (hs.estimate le_rfl g₀ ht).trans
    (mul_le_mul_of_nonneg_right ((h.start_loss hm hh).trans
      (mul_le_mul_of_nonneg_right h₃ (by positivity))) hw)
  apply hd.le
  linarith only [h₄,mul_le_of_le_one_right (Real.sqrt_nonneg η) hw',
    mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg η)]

end Input

end Amplify
end DelayedHopf
