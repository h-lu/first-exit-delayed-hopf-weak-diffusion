module

public import HopfSolutions.Proof.SpinPower

/-! Uniform comparison of central intensity with the logistic reference after the threshold. -/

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
local notation "C₃" => (cond a*C₂)
local notation "a₂" => (2+cond a)
local notation "I₁" => (intensity a η χ Z₁ U)
local notation "e₁" => (fun s => Logistic.defect a.p P₀ (s₁ s) (‖Z₂ s‖^2))
local notation "W₁" => (fun s => sourcePower (center (U s)) (rest a η χ X (U s)) (Z₂ s) (e₁ s))
local notation "φ₁" => (fun s => fall a.p (s-x))
local notation "U₁" => ((a₂+2)*C₃)
local notation "U₂" => (fastCost a a₂ K v C₃)
local notation "U₃" => (slowCost a a₂ K)
local notation "U₄" => (radialCost a a₂ K v C₃)

namespace Stage
variable (g₁ : Stage a b η χ u X V₀ K M v α x T P V S U)
include g₁

lemma prices :
    0 ≤ U₁ ∧ 0 ≤ U₂ ∧ 0 ≤ U₃ ∧ 0 ≤ U₄ := by
  have h := g₁.input
  have hp : 0 ≤ a₂ := (g₁.size (t := x) ⟨le_rfl,g₁.start.2⟩).nn
  obtain ⟨h₁,h₂,h₃⟩ := cost_nn h.valid hp h.kp.le g₁.positive.le v
  exact ⟨mul_nonneg (by positivity) g₁.positive.le,h₂,h₁,h₃⟩

lemma terminal_power :
    |I₁ T| ≤ ((U₁+U₂)*η^α*φ₁ T + U₃*(η*√η))*Amplify.charge a.p U₄ := by
  have h := g₁.input
  have he := h.small.1
  have hp := h.valid.p_pos
  obtain ⟨h₁,h₂,h₃,h₄⟩ := g₁.prices
  have hv : Span a.p U₄ E₁ x T :=
    ⟨h.valid.p_pos,h₄,g₁.span.small,g₁.start.2,g₁.span.length⟩
  have hc : ContinuousOn (fun s => |I₁ s|) (Icc x T) := by
    intro t ht
    have hd := intensity_deriv (ζ := Z₁) h.valid he g₁.run g₁.mean (g₁.shift ht)
    exact hd.continuousAt.abs.continuousWithinAt
  have hx : |I₁ x| ≤ U₁*η^α := (g₁.crude ⟨le_rfl,g₁.start.2⟩).trans_eq (by ring)
  apply (hv.compare (by positivity : 0 ≤ U₁*η^α) (by positivity : 0 ≤ U₂*η)
    (by positivity : 0 ≤ U₃*(η*√η)) (by positivity : 0 ≤ 2*a.p)
    hc hx (fun _ ht => g₁.intensity_support ht)).trans
  apply mul_le_mul_of_nonneg_right _ (Amplify.charge_pos ..).le
  rw [← neg_mul (2:ℝ) a.p]
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have hs := (mul_le_mul (Fast.eta_sqrt h.small)
    ((sub_le_self T g₁.start.1).trans g₁.stop) (sub_nonneg.mpr g₁.start.2)
    (Real.sqrt_nonneg η)).trans g₁.small.before.short
  linarith only [mul_le_mul_of_nonneg_left hs h₂]

end Stage


def powerPrice (a : Data) (K M v : ℝ) :=
  let A := 2+cond a
  let H := cond a*boundCost a K M v
  ((A+2)*H+fastCost a A K v H+slowCost a A K)*
    Amplify.charge a.p (radialCost a A K v H)

namespace Stage
variable (g₁ : Stage a b η χ u X V₀ K M v α x T P V S U)
include g₁

lemma powerPrice_nn : 0 ≤ powerPrice a K M v := by
  obtain ⟨h₁,h₂,h₃,_⟩ := g₁.prices
  exact mul_nonneg (add_nonneg (add_nonneg h₁ h₂) h₃) (Amplify.charge_pos ..).le

lemma accurate (ht : t ∈ Icc x T) :
    |I₁ t| ≤ powerPrice a K M v*(η^α*φ₁ t + η*√η) := by
  obtain ⟨h₁,h₂,h₃,_⟩ := g₁.prices
  have he := g₁.input.small.1
  have hf := fall_pos a.p (t-x)
  have hc := Amplify.charge_pos a.p U₄
  apply (g₁.restrict ht).terminal_power.trans
  change _ ≤ (U₁+U₂+U₃)*Amplify.charge a.p U₄ * _
  linarith only [show 0 ≤ (U₁+U₂)*η*√η*Amplify.charge a.p U₄ by positivity,
    show 0 ≤ U₃*η^α*φ₁ t*Amplify.charge a.p U₄ by positivity]
end Stage

end Spin
end DelayedHopf
