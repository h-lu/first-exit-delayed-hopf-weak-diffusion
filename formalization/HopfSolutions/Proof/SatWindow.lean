module

public import HopfSolutions.Proof.SatAccurate

/-! Uniform logarithmic-window comparison for every usable seed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Saturate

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
variable {Z h h₀ g₀ C C₀ C₁ C₅ B₁ K₁ M₁ D₀ ρ₀ ι : ℝ}
variable {C₆ : Covers}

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
local notation "C₁'" => (Amplify.price₀ a K M)
local notation "C₂" => (Spin.cond a*Spin.boundCost a K M v)
local notation "C₃" => (Spin.powerPrice a K M v)
local notation "a₁" => (η^(8/3:ℝ))
local notation "A₂" => (‖Prod.fst (signal a b η χ u X)‖)
local notation "w₁" => (Logistic.ray a.p (a₁*A))
local notation "q₁" => (Logistic.seed a b η χ u X)
local notation "w₂" => (Logistic.ray a.p q₁)
local notation "t₁" => (thresholdTime a b η χ u X v)
local notation "D₁" => (fun s => Logistic.weight P₀ (‖Z₂ s‖^2))
local notation "J₁" => (Start a b η χ X S m₁ r₁ K A₁ K (η^2*K) A₁ x P V Z₁ (a₁*A) (Amplify.fee a M*η^α))
local notation "g₁'" => (Spin.Stage a b η χ u X V₀ K M v α x T P V S U)
local notation "V₁" => (fun t => Patch.draw m₁ (N a η) X (U t))
local notation "P₁" => (Fast.selected a b η χ u X)
local notation "S₁" => (Fast.solution a b η χ u X)
local notation "X₀" => (X ∈ sublevel a η b.g₀)
local notation "I₀'" => (Input a b η χ u X V₀ K P₁ S₁)
local notation "J₂" => (Patch.Ready a b K (bound a K) D H C η d)
local notation "T₂" => (Traced a b η χ u X U T (η^d))
local notation "ε₁" => (η^α)
variable {j₁ j₂ : ℕ}
local notation "hD" => (V₀ η χ u X ≤ M*ε₁*A₂)
local notation "pT" => (Logistic.Timing a.p η q₁ v t₁ C₀)
local notation "U₀" => (Supply a b χ₀ V₀ K D H)
local notation "A₃" => (2+Spin.cond a)
local notation "C₄" => (latePrice A₃ C₂ C₃ a.p v)

lemma prefactors (hα : 0 < α) (hd : 0 < δ) (A B : ℝ) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), A*η^α ≤ 1 ∧ 3*(A*η^α) ≤ δ/8 ∧ B*η^α ≤ δ := by
  filter_upwards [(Logistic.scale_mul hα A).eventually_le_const zero_lt_one,
    (Logistic.scale_mul hα A).eventually_le_const (show 0 < δ/24 by positivity),
    (Logistic.scale_mul hα B).eventually_le_const hd] with η h₁ h₂ h₃
  exact ⟨h₁,by linarith,h₃⟩

lemma level (ha : a.Valid) (hv : 0 < v) (hu : v < √a.p/10) :
    v ∈ Ioc 0 1 ∧ v^2 ≤ a.p := by
  have hh := Real.sqrt_le_one.mpr ha.p_lt_one.le
  have hp := Real.sq_sqrt ha.p_pos.le
  exact ⟨⟨hv,by linarith⟩,by nlinarith⟩

theorem Supply.logWindow (w₀ : U₀) (hs : SignalBounds a b χ₀ j₁)
    (hv : 0 < v) (hu : v < √a.p/10) :
    Logistic.LogWindow a b χ₀ v V₀ := by
  intro c M D₀ hc hM _ C₅ hC δ hd
  obtain ⟨h₁,h₂⟩ := level w₀.valid hv hu
  let C := Logistic.cap a.p c D₀ v
  let B := latePrice (2+Spin.cond a) (Spin.cond a*Spin.boundCost a K M v)
    (Spin.powerPrice a K M v) a.p v
  have ha : (1/10:ℝ) ∈ Ioc (0:ℝ) (1/4) := by constructor <;> norm_num
  refine ⟨allowance (1+price₀ a K M) δ,allowance_pos _ hd,?_⟩
  filter_upwards [w₀.linked hs hM.le ha h₁ (C+C₅) 2,
    Logistic.threshold w₀.valid hs hc M D₀ hv V₀,
    prefactors ha.1 hd (price₀ a K M) B,eta_small] with η h₃ h₄ h₅ he χ hχ u hm X hx hv'
  let t := thresholdTime a b η χ u X v
  have ht := h₄ χ hχ u hm X hx hv'
  have hL : 0 ≤ L η := zero_le_one.trans he.2.2.1
  have hT : t+C₅*L η ≤ (C+C₅)*L η := by
    rw [add_mul]
    exact add_le_add ht.bound le_rfl
  have hg := h₃ χ hχ u hm X hx hv'.2 t (t+C₅*L η) ht.pos.le
    (le_add_of_nonneg_right (mul_nonneg hC.le hL)) hT ht.reach
  exact ⟨fun _ h => hg.early hx h₂ hd h₅.1 h₅.2.1 h,fun _ h => hg.late hx h₅.2.2 h⟩

end Saturate
end DelayedHopf
