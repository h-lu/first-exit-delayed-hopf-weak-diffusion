module

public import HopfSolutions.Proof.SpinGap

/-! Joining the growth estimate to the rotating comparison at a prescribed reference level. -/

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

structure Stage (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (X : Space)
    (V₀ : Variations) (K M v α x T : ℝ) (P : Jet) (V : ℝ → Jet)
    (S : Finset ℤ) (U : ℝ → Jet) : Prop where
  input : Input a b η χ u X V₀ K P V
  small : Ready a K M v α η
  phase : |χ| ≤ angle a
  level : 0 < v
  cross : Logistic.ray a.p ‖origin a b η χ u X‖ x = v
  start : x ∈ Icc (0:ℝ) T
  stop : T ≤ terminal η
  mean : 0 ∈ S
  run : Run a b η χ X S (smallDegree η) P T U
  early : ∃ A, GrowthPhase a b η χ u X A α x K (price₀ a K M) S U ∧
    Logistic.ray a.p (η^(8/3:ℝ)*A) x ≤ 1

namespace Stage
variable (g₁ : Stage a b η χ u X V₀ K M v α x T P V S U)
include g₁

lemma span : Span a.p k₀ E₁ x T := by
  have h := g₁.input
  exact ⟨h.valid.p_pos,back_nn h.valid h.kp.le v,Real.rpow_nonneg h.small.1.le _,g₁.start.2,
    (mul_le_mul_of_nonneg_left ((sub_le_self _ g₁.start.1).trans g₁.stop)
      (Real.rpow_nonneg h.small.1.le _)).trans g₁.small.short⟩

lemma shift : Icc x T ⊆ Icc 0 T := Icc_subset_Icc_left g₁.start.1
lemma time (ht : t ∈ Icc x T) : t ∈ Icc 0 T₀ := ⟨(g₁.shift ht).1,ht.2.trans g₁.stop⟩
lemma price : 0 < C₁ := (g₁.input.constant g₁.small.before).1
lemma model (t) : ‖Z₂ t‖ ≤ 2 := model_cap (g₁.input.valid.plateau_pos g₁.input.small.1) g₁.small.cap ..

lemma initial : D₁ x ≤ A₀' ∧ H₁ x ≤ 4*C₁*√η := by
  have h := g₁.input
  have hc := angle_one g₁.phase
  have hr := h.mixed.radius.le
  obtain ⟨A,hh,hA⟩ := g₁.early
  have ht : x ∈ Icc (0:ℝ) x := ⟨g₁.start.1,le_rfl⟩
  constructor
  · apply (total_upper h.valid hc hr (Logistic.turn_norm ..) _ _ _).trans
    apply (mul_le_mul_of_nonneg_left (total_bound (hh.distance x ht).bound S)
      (by norm_num : (0:ℝ) ≤ 4)).trans
    have hp := g₁.price
    have he := h.small.1
    have hs := (hierarchy h.small g₁.small.before.exponent).2.1
    linarith only [mul_le_mul_of_nonneg_left hs hp.le,
      mul_le_of_le_one_right (by positivity : 0 ≤ C₁*η^α) hA]
  apply (high_upper h.valid hc hr).trans
  exact (mul_le_mul_of_nonneg_left (hh.modes x ht) (by norm_num : (0:ℝ) ≤ 4)).trans_eq
    (by ring)
end Stage

end Spin
end DelayedHopf
