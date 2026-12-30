module

public import HopfSolutions.Proof.SpinPowerCost

/-! Application of the coefficient estimates to the scalar intensity discrepancy. -/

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

lemma clock (ht : t ∈ Icc x T) : |s₁ t-P₀| ≤ K*η^2 := by
  have h := g₁.input
  have he := h.small.1
  have hv := g₁.time ht
  apply (h.clock _ ⟨hv.1,?_⟩).2
  rw [le_div_iff₀ he,mul_comm]
  exact (mul_le_mul_of_nonneg_left hv.2 he.le).trans (g₁.small.before.time.trans one_le_two)

lemma crude (ht : t ∈ Icc x T) : |I₁ t| ≤ (a₂+2)*(C₃*η^α) :=
  intensity_le g₁.input.mixed.radius (g₁.size ht) (g₁.model t) (g₁.distance ht)

lemma supply_le (ht : t ∈ Icc x T) :
    |W₁ t| ≤ supply (2*a.p) (U₂*η) (U₃*(η*√η)) x t := by
  have h := g₁.input
  have hr := h.mixed.radius
  have ha := h.valid
  have he := h.small.1
  have hm := g₁.size ht
  have h₁ := rest_le he h.mixed.toConditions (g₁.run.kept t) hm
  have h₂ := square_modes ha.p_pos he.le (sub_nonneg.mpr ht.1) (total_nn hr.le ..)
    (g₁.modes ht)
  have h₃ := refined_defect ha he g₁.small.cap g₁.level g₁.cross χ t (g₁.clock ht)
  exact (power_le (center_le hr hm) (g₁.model t) _ _).trans
    (power_cost ha h.small hm.nn h.kp.le h₂ h₁ h₃)

lemma intensity_support (ht : t ∈ Icc x T) :
    Support (fun s => |I₁ s|) (Icc x T) t
      ((-(2*a.p)+Spin.scale a.p U₄ E₁ (t-x))*|I₁ t| +
        supply (2*a.p) (U₂*η) (U₃*(η*√η)) x t) := by
  have h := g₁.input
  have hd := intensity_deriv (ζ := Z₁) h.valid h.small.1 g₁.run g₁.mean (g₁.shift ht)
  have hw := at_plateau h.valid h.small.1 g₁.small.cap g₁.level g₁.cross χ t
  apply (abs_support hd _).le
  exact add_le_add (mul_le_mul_of_nonneg_right
    (radial_cost h.valid h.small (g₁.size ht).nn h.kp.le g₁.positive.le
      g₁.small.before.exponent (g₁.clock ht) hw (g₁.crude ht)) (abs_nonneg _)) (g₁.supply_le ht)

end Stage

end Spin
end DelayedHopf
