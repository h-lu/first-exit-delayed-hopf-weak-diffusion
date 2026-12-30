module

public import HopfSolutions.Proof.AmpBounds

/-! Hypotheses for amplification on any prefix of the chosen interval. -/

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

structure Start (a : Data) (b : Setup) (η χ : ℝ) (X : Space) (S : Finset ℤ) (m : ℕ)
    (r K c M H B T₁ : ℝ) (P : Jet) (V : ℝ → Jet) (ζ : ℂ) (x δ : ℝ) : Prop where
  valid : a.Valid
  ep : 0 < η
  pos : 0 < K
  zero : 0 ∈ S
  time : T₁ ≤ terminal η
  solution : Shift.Solution (actual a b η χ X) m r (terminal η) (heatCost a) c M H B P V
  heat : heatCost a*c ≤ 1
  drift : c ≤ K*√η
  beta : M ≤ K
  small : B ≤ K*√η
  initial : Budget m r (K*√η) P
  tails : ∀ t ∈ Icc 0 T₁, Tail S m r (√η*x) (V t)
  scalar : ‖ζ‖ ≤ x
  window : Interval a.p (growthCost K) √η x T₁
  radial : ∀ t ∈ Icc 0 T₁, |Logistic.defect a.p (plateau a η) (fromVertex a b η χ X t)
    (‖Logistic.model a.p (plateau a η) χ ζ t‖^2)| ≤ K*√η
  error : total S m r (P-V 0-single (Logistic.model a.p (plateau a η) χ ζ 0)) ≤ δ*x
  nonneg : 0 ≤ δ
  improve : lossBound a.p (growthCost K) √η T₁ δ < 1

local notation "F₀" => (actual a b η χ X)
local notation "P₀" => (plateau a η)
local notation "s₁" => (fromVertex a b η χ X)
local notation "z₀" => (Logistic.model a.p P₀ χ ζ)
local notation "U₀" => (fun s => single (z₀ s))
local notation "e₀" => (fun s => Logistic.defect a.p P₀ (s₁ s) (‖z₀ s‖^2))
local notation "G₀" => (fun s => single ((e₀ s:ℂ)*z₀ s))
local notation "Y₀" => (U - V - U₀)
local notation "E₀" => (fun s => total S m r (Y₀ s))
local notation "D₀" => (fun s => cubic (U s) - cubic (V s) - cubic (U₀ s))

local notation "w₀" => (Logistic.ray a.p x)
local notation "C₀" => (growthCost K)
local notation "L₁" => (lossBound a.p C₀ √η T₁ δ)
local notation "m₁" => (smallDegree η)
local notation "r₁" => (Fast.width η)
local notation "T₀" => (Fast.terminal η)

namespace Start
variable (h₀ : Start a b η χ X S m r K c M H B T₁ P V ζ x δ)
include h₀

lemma mixed (ht : t ∈ Icc 0 T₁) : Budget m r B (V t) :=
  h₀.solution.path.budget t ⟨ht.1,ht.2.trans h₀.time⟩

lemma scalar_le (t) : ‖z₀ t‖ ≤ w₀ t :=
  (Logistic.model_le (h₀.valid.plateau_pos h₀.ep) ..).trans
    (mul_le_mul_of_nonneg_right h₀.scalar (Real.exp_pos _).le)

lemma shorter (ht : T ∈ Icc 0 T₁) : Interval a.p C₀ √η x T :=
  ⟨h₀.valid.p_pos,growth_pos h₀.pos,h₀.window.small,h₀.window.start,ht.1,
    (h₀.window.range ht).2,(mul_le_mul_of_nonneg_left ht.2 (Real.sqrt_nonneg _)).trans
      h₀.window.short⟩

lemma short_loss (ht : T ≤ T₁) : lossBound a.p C₀ √η T δ ≤ L₁ :=
  mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht
    (mul_nonneg (growth_pos h₀.pos).le (Real.sqrt_nonneg _)))) (charge_pos ..).le

lemma stage (ht : t ∈ Icc 0 T₁) (hh : E₀ t ≤ w₀ t) :
    Stage K √η (w₀ t) (E₀ t) (√η*x) :=
  ⟨h₀.pos,h₀.window.small,⟨(h₀.window.ray_pos _).le,(h₀.window.range ht).2⟩,
    ⟨total_nn h₀.solution.radius.le ..,hh⟩,
    ⟨mul_nonneg (Real.sqrt_nonneg _) h₀.window.start.le,
      mul_le_mul_of_nonneg_left (h₀.window.range ht).1 (Real.sqrt_nonneg _)⟩⟩

end Start

end Amplify
end DelayedHopf
