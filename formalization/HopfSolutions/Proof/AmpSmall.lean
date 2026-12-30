module

public import HopfSolutions.Proof.AmpSupply
public import HopfSolutions.Proof.LogisticPeak

/-! Uniform room for logarithmic amplification including the prescribed variation exponent. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Amplify

open Tracks Spectral Passage Growth
variable {a : Data} {b : Setup} {η χ χ₀ c h k K B v p ρ s t y z x r l M D w A R T : ℝ}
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

def fee (a : Data) (M : ℝ) := M + 2/a.p
def factorCost (a : Data) (K M : ℝ) := (fee a M + growthCost K)*charge a.p (growthCost K)

lemma fee_pos (ha : a.Valid) (hm : 0 ≤ M) : 0 < fee a M :=
  add_pos_of_nonneg_of_pos hm (div_pos zero_lt_two ha.p_pos)

lemma factor_pos (ha : a.Valid) (hk : 0 < K) (hm : 0 ≤ M) : 0 < factorCost a K M :=
  mul_pos (add_pos (fee_pos ha hm) (growth_pos hk)) (charge_pos ..)

structure Scale (a : Data) (K M α η : ℝ) : Prop where
  exponent : α ∈ Ioc 0 (1/4)
  positive : 0 ≤ M
  time : η*terminal η ≤ 1
  short : √η*terminal η ≤ η^α
  radial : (K+a.B)*η ≤ K*√η
  improve : factorCost a K M*η^α < 1

theorem scale (a : Data) (hK : 0 < K) (hM : 0 ≤ M) (hα : α ∈ Ioc 0 (1/4)) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), Scale a K M α η := by
  have ht : Tendsto (fun η => (K+a.B)*√η) (𝓝[>] 0) (𝓝 0) := by
    simpa using Fast.sqrt_zero.const_mul (K+a.B)
  filter_upwards [eta_small,Fast.eta_time.eventually_le_const zero_lt_one,
    Fast.quarter_time.eventually_le_const zero_lt_one,ht.eventually_le_const hK,
    (Logistic.scale_mul hα.1 (factorCost a K M)).eventually_lt_const zero_lt_one]
      with η he h₁ h₂ h₃ h₄
  have he' := he.1
  refine ⟨hα,hM,?_,?_,?_,h₄⟩
  · linarith only [he',h₁]
  · apply le_trans _ (Real.rpow_le_rpow_of_exponent_ge he' he.2.1 hα.2)
    rw [← quarter_sq he',mul_assoc]
    apply mul_le_of_le_one_right (by positivity)
    linarith only [h₂,Real.rpow_pos_of_pos he' (1/4:ℝ)]
  · simpa only [mul_assoc,Real.mul_self_sqrt he'.le] using
      mul_le_mul_of_nonneg_right h₃ (Real.sqrt_nonneg η)

end Amplify
end DelayedHopf
