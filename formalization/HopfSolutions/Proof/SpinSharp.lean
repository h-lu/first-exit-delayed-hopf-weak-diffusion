module

public import HopfSolutions.Proof.SpinStable

/-! Decay with the same uniform constant as in the full distance bound. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Spin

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
local notation "m₁" => (smallDegree η)
local notation "r₁" => (Fast.width η)
local notation "T₀" => (Fast.terminal η)
local notation "F₀" => (Fast.actual a b η χ X)
local notation "s₁" => (fromVertex a b η χ X)
local notation "P₀" => (plateau a η)
local notation "A₁" => (K*Real.sqrt η)
local notation "Z₁" => (Amplify.origin a b η χ u X)
local notation "Z₂" => (Logistic.model a.p P₀ χ Z₁)
local notation "V₃" => (fun t => single (Z₂ t))
local notation "Y₁" => (state a η χ Z₁ U)
local notation "D₁" => (fun s => total S m₁ r₁ (Y₁ s))
local notation "H₁" => (fun s => high S m₁ r₁ (Y₁ s))
local notation "C₁" => (Amplify.price₀ a K M)
local notation "k₀" => (backCost a K v)
local notation "E₁" => (η^(α/2))
local notation "A₀'" => (16*C₁*η^α)
local notation "B₀'" => (24*K*√η)
local notation "C₂" => (boundCost a K M v)
local notation "q₁" => (fun s => Spin.scale a.p k₀ E₁ (s-x))

namespace Stage
variable (g₁ : Stage a b η χ u X V₀ K M v α x T P V S U)
include g₁

lemma price_le : 4*C₁*Amplify.charge a.p k₀ ≤ C₂ := by
  have hk := g₁.input.kp
  have hp := g₁.price
  unfold boundCost
  exact mul_le_mul_of_nonneg_right (by linarith) (Amplify.charge_pos ..).le

lemma positive : 0 < cond a*C₂ :=
  mul_pos (cond_pos g₁.input.valid)
    (lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) g₁.price)
      (Amplify.charge_pos ..)) g₁.price_le)

lemma modes (ht : t ∈ Icc x T) :
    high S m₁ r₁ (U t) ≤ cond a*C₂*√η*Real.exp (-(3*a.p/2)*(t-x)) := by
  have h := g₁.input
  have hp := cond_pos h.valid
  apply (high_lower (ζ := Z₁) (η := η) h.valid (angle_one g₁.phase)
    h.mixed.radius.le).trans
  apply (mul_le_mul_of_nonneg_left (g₁.restrict ht).terminal_high hp.le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left g₁.price_le hp.le) (Real.sqrt_nonneg η)) (Real.exp_pos _).le)
  exact le_of_eq (by ring)

end Stage

end Spin
end DelayedHopf
