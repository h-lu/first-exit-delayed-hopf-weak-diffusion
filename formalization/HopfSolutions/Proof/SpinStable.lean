module

public import HopfSolutions.Proof.SpinClose

/-! Control of the nonzero frequencies and recovery of the original solution bounds. -/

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

lemma restrict (ht : t ∈ Icc x T) : Stage a b η χ u X V₀ K M v α x t P V S U :=
  ⟨g₁.input,g₁.small,g₁.phase,g₁.level,g₁.cross,⟨g₁.start.1,ht.1⟩,
    ht.2.trans g₁.stop,g₁.mean,g₁.run.restrict (g₁.shift ht),g₁.early⟩

lemma stable (ht : t ∈ Icc x T) :
    Support H₁ (Icc x T) t ((-(3*a.p/2)+q₁ t)*H₁ t + supply (3*a.p/2) 0 0 x t) := by
  have h := g₁.input
  have h₁ := ((g₁.close ht).trans g₁.small.improve.le)
  have h₂ := (hierarchy h.small g₁.small.before.exponent).2.2.2
  have hv := rate_le h.valid h.kp.le h.small g₁.small g₁.level g₁.cross χ t
  have hh := Spin.oscillation (ζ := Z₁) h.valid h.small.1 (angle_one g₁.phase)
    h.mixed.toConditions g₁.run (g₁.small.phase χ g₁.phase) g₁.mean g₁.shift ht (g₁.time ht)
    (g₁.model t) h₁ h₂
  simp only [supply,zero_mul,mul_zero,add_zero]
  apply hh.le
  exact mul_le_mul_of_nonneg_right (add_le_add (by linarith) hv) (total_nn h.mixed.radius.le ..)

lemma terminal_high :
    H₁ T ≤ 4*C₁*√η*Real.exp (-(3*a.p/2)*(T-x))*Amplify.charge a.p k₀ := by
  have h := g₁.input
  have hp := h.valid.p_pos
  have hk := g₁.price
  have he := h.small.1
  simpa only [high,zero_mul,add_zero] using
    (g₁.span.compare (A := 4*C₁*√η) (B := 0) (D := 0) (c := 3*a.p/2)
      (by positivity) le_rfl le_rfl (by positivity)
      (Spin.continuous (ζ := Z₁) (S₀ := S.erase 0) (r := r₁) h.valid he g₁.run g₁.shift)
      g₁.initial.2 (fun _ ht => g₁.stable ht))

lemma distance (ht : t ∈ Icc x T) :
    Budget m₁ r₁ (cond a*C₂*η^α) (U t - single (Z₂ t)) := by
  have h := g₁.input
  rw [mul_assoc]
  exact (recover h.valid (angle_one g₁.phase) h.mixed.radius.le g₁.mean
    (g₁.run.kept t)).le (mul_le_mul_of_nonneg_left (g₁.close ht) (cond_pos h.valid).le)

lemma size (ht : t ∈ Icc x T) : Budget m₁ r₁ (2+cond a) (U t) := by
  have h := g₁.input
  exact Spin.size h.valid (angle_one g₁.phase) h.mixed.radius.le g₁.mean (g₁.run.kept t)
    (g₁.model t) ((g₁.close ht).trans (g₁.small.improve.le.trans
      (hierarchy h.small g₁.small.before.exponent).2.2.2))

end Stage

end Spin
end DelayedHopf
