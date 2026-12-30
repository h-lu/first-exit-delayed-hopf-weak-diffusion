module

public import HopfSolutions.Proof.PatchAccuracy

/-! Uniform geometry and tolerances for physical reconstruction. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Patch

open Tracks Spectral Passage Growth
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X : Space} {u : Trajectory} {i : Channel} {j n : ℤ} {d m : ℕ} {S : Finset ℤ}
variable {P Q J W : Jet} {U V : ℝ → Jet} {I : Set ℝ} {f g : ℕ → ℂ}

open Fast Band
variable {T₁ ε δ H L₀ A₀ B₀ K₀ : ℝ} {ζ : ℂ} {F : Fast.System}
variable {Y Z : ℝ → Jet} {q : ℝ → ℂ}
variable {α β₀ γ e d₀ d₁ v₀ : ℝ} {ξ ζ₀ z₀ z₁ c₀ c₁ : ℂ}
variable {V₀ : Variations} {I₀ : Set ℝ} {S₀ : Finset ℤ}

open Rebuild
variable {Z R₀ ξ₀ h h₀ g₀ C C₀ C₁ B₁ K₁ : ℝ} {N₀ : ℤ}
variable {F₁ F₂ : ℕ → ℤ → ℂ} {p₁ p₂ : ℤ → ℂ}

local notation "s₁" => (fromVertex a b η χ X)
local notation "N₁" => (N a η)
local notation "F₀" => (Fast.actual a b η χ X)
local notation "R₁" => (Band.force a b η χ X)
local notation "t₁" => (tick a b η χ X)
local notation "p₁'" => (path a b η χ X m U)
local notation "p₂'" => (velocity a b η χ X S m U)
local notation "I₁" => (Icc (s₁ 0) (s₁ T))
local notation "m₁" => (smallDegree η)
local notation "r₁" => (Fast.width η)
local notation "T₀" => (Fast.terminal η)
local notation "r₂" => (b.Rstar*η)
local notation "m₂" => (bigDegree b η)
local notation "A₁" => (K*Real.sqrt η)
local notation "p₃" => (path a b η χ X m₁ U)
local notation "p₄" => (velocity a b η χ X S m₁ U)
local notation "e₁" => (noise (price a K A) η)
local notation "D₁" => (gradCost a*A)
local notation "k₁" => (lossRate a 1 M A)
local notation "V₁" => (fun t => draw m₁ N₁ X (U t))

structure Ready (a : Data) (b : Setup) (K A M H C η : ℝ) (d : ℕ) : Prop where
  cap : 0 ≤ A
  trueCap : A ≤ M
  physical : 0 < b.Rstar*η
  initial : width η/2 ≤ b.Rstar*η/4
  source : width η/2 ≤ a.σ/4
  arch : width η/4 ≤ DampingEnergy.period
  narrow : width η ≤ 1
  gradient : η^2*(‖(N a η:ℂ)‖+(smallDegree η:ℝ)/width η) ≤ gradCost a
  edge : LocalPDE.decay (η^2) (width η/4) ≤ 1/2
  first : noise (price a K A) η ≤ η^d
  clock : η*terminal η ≤ 1
  trace : traceCost (M+A) H (gradCost a*A) *
    (Real.exp (lossRate a 1 M A*(C*L η))*noise (price a K A) η)/η^2 ≤ (η^d)^2

lemma ready (ha : a.Valid) (hR : 0 < b.Rstar) (hk : 0 ≤ K)
    (hA : 0 ≤ A) (hm : A ≤ M) (H C : ℝ) (d : ℕ) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), Ready a b K A M H C η d := by
  have hp := price_nn hk hA a
  filter_upwards [eta_small,grad_small ha,Fast.quarter_zero.eventually_le_const (half_pos hR),
    Fast.width_zero.eventually_le_const (half_pos ha.σ_pos),
    Fast.width_zero.eventually_le_const DampingEnergy.period_pos,
    Fast.width_zero.eventually_le_const zero_lt_one,edge_decay 1,
    eta_tendsto.eventually_le_const (by norm_num : (0:ℝ)<1/2),
    rapid hp d,Fast.eta_time.eventually_le_const zero_lt_one,
    rapid_estimate hp (M+A) (lossRate a 1 M A*C) H (gradCost a*A) d]
    with η he hg h₁ h₂ h₃ h₄ h₅ h₆ hf ht hu
  have hη := he.1
  have hw := width_pos hη
  rw [mul_assoc (lossRate ..) C] at hu
  refine ⟨hA,hm,mul_pos hR hη,?_,by linarith,by linarith,h₄,hg,
    h₅.trans (by rw [pow_one]; exact h₆),hf,?_,hu⟩
  · rw [Fast.width_eq hη]
    linarith only [mul_le_mul_of_nonneg_left h₁ hη.le]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hη.le).trans ht

end Patch
end DelayedHopf
