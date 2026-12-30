module

public import HopfSolutions.Proof.AmpError

/-! Uniform high modes and continuation up to the amplification threshold. -/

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
variable (hT : T ≤ T₁) (g₀ : Run a b η χ X S m P T U)
include hT g₀

lemma full (ht : t ∈ Icc 0 T) :
    Budget m r (E₀ t+√η*x+(B+w₀ t)) (U t) :=
  budget_full h₀.solution.radius.le (h₀.mixed ⟨ht.1,ht.2.trans hT⟩) (h₀.cost hT g₀ ht)
    (h₀.scalar_le t)

lemma bounded (ht : t ∈ Icc 0 T) : Budget m r (3+K) (U t) := by
  have hi : t ∈ Icc 0 T₁ := ⟨ht.1,ht.2.trans hT⟩
  have hh := h₀.improved hT g₀ ht
  have hx := (h₀.window.range hi).1
  have hw := (h₀.window.range hi).2
  have hu := h₀.window.small.2
  apply (h₀.full hT g₀ ht).le
  linarith only [hh,hx,hw,h₀.small,mul_le_of_le_one_left h₀.window.start.le hu,
    mul_le_of_le_one_right h₀.pos.le hu]

lemma high_estimate : high S m r (U T) ≤ 2*(K*√η)*charge a.p C₀ := by
  have hi := h₀.shorter ⟨g₀.positive,hT⟩
  have hh : high S m r (U 0) ≤ 2*(K*√η) := by
    apply (high_le h₀.solution.radius.le ..).trans
    rw [g₀.init_total]
    exact total_bound h₀.initial.bound _
  have hk := h₀.pos
  apply hi.modes (g₀.high_cont r) (by positivity) hh
  intro t ht
  have ht' : t ∈ Icc 0 T₁ := ⟨ht.1,ht.2.trans hT⟩
  have hs := h₀.stage ht' (h₀.improved hT g₀ ht)
  have hd := g₀.high_support ht h₀.solution.toConditions h₀.heat (hT.trans h₀.time)
    (h₀.full hT g₀ ht)
  exact hd.le (mul_le_mul_of_nonneg_right (hs.hrate h₀.drift h₀.solution.cubic h₀.beta
    ⟨(h₀.mixed ht').nn,h₀.small⟩) (total_nn h₀.solution.radius.le ..))

omit hT g₀ in
theorem evolution (hs : Symmetric S) (hp : rev P = P) :
    ∃ U, Run a b η χ X S m P T₁ U := by
  have hp' := h₀.pos
  apply exists_run hs h₀.window.time hp h₀.solution.radius (by positivity : 0 ≤ 3+K)
  intro t ht U h n _
  have hh := h₀.bounded ht.2 h (right_mem_Icc.mpr ht.1)
  exact (Shift.mass h₀.solution.radius.le hh).mode _ _

end Start

end Amplify
end DelayedHopf
