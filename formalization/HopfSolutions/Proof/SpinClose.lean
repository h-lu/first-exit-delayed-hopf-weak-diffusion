module

public import HopfSolutions.Proof.SpinStage

/-! Closure of the rotating distance bootstrap through the end of the growth interval. -/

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

lemma support_distance (ht : t ∈ Icc x T) (hd : D₁ t ≤ E₁) :
    Support D₁ (Icc x T) t (q₁ t * D₁ t + B₀') := by
  have h := g₁.input
  have he := h.small.1
  have hu := hierarchy h.small g₁.small.before.exponent
  have hv := rate_le h.valid h.kp.le h.small g₁.small g₁.level g₁.cross χ t
  have hh := Spin.distance (ζ := Z₁) h.valid he (angle_one g₁.phase)
    h.mixed.toConditions g₁.run (g₁.small.phase χ g₁.phase) g₁.mean g₁.shift ht (g₁.time ht)
    (g₁.model t) hd hu.2.2.2
  apply hh.le
  apply add_le_add (mul_le_mul_of_nonneg_right hv (total_nn h.mixed.radius.le ..))
  have h₂ := (show η^2 ≤ η by nlinarith only [he,h.small.2]).trans hu.1
  linarith only [mul_le_mul_of_nonneg_left h₂ h.kp.le,h.radial g₁.small.before (g₁.time ht)]

lemma gain_le :
    (A₀'+B₀'*(T-x))*Amplify.charge a.p k₀ ≤ C₂*η^α := by
  have h := g₁.input
  have hs := (mul_le_mul_of_nonneg_left ((sub_le_self T g₁.start.1).trans g₁.stop)
    (Real.sqrt_nonneg η)).trans g₁.small.before.short
  rw [boundCost,mul_right_comm _ (Amplify.charge ..)]
  apply mul_le_mul_of_nonneg_right _ (Amplify.charge_pos ..).le
  linarith only [mul_le_mul_of_nonneg_left hs h.kp.le]

lemma close (ht : t ∈ Icc x T) : D₁ t ≤ C₂*η^α := by
  have h := g₁.input
  have hp := g₁.price
  have hk := h.kp
  have he := h.small.1
  exact (g₁.span.bootstrap (A := A₀') (B := B₀') (by positivity) (by positivity)
    (Spin.continuous h.valid he g₁.run g₁.shift)
    g₁.initial.1 (fun _ hs => g₁.support_distance hs)
    (g₁.gain_le.trans_lt g₁.small.improve) _ ht).trans g₁.gain_le

end Stage

end Spin
end DelayedHopf
