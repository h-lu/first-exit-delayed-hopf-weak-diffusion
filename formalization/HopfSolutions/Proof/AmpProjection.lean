module

public import HopfSolutions.Proof.AmpEvolution
public import HopfSolutions.Proof.ShiftReflection
public import HopfSolutions.Proof.TransferBasis

/-! Reality and angular decay of the selected vertex projection and the stable mixed solution. -/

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

open Emission Completion
variable {h₀ g₀ : ℝ} {d₀ : UniformData a χ₀ h₀ g₀} {V₀ : Variations}
local notation "m₁" => (smallDegree η)
local notation "r₁" => (Fast.width η)
local notation "T₀" => (Fast.terminal η)
local notation "F₀" => (actual a b η χ X)
local notation "P₁" => (Fast.selected a b η χ u X)
local notation "S₁" => (Fast.solution a b η χ u X)
local notation "s₁" => (fromVertex a b η χ X)
local notation "s₂" => (Fast.tip a b η χ X)
local notation "P₀" => (plateau a η)
local notation "a₁" => (η^(8/3:ℝ))
local notation "ζ₁" => (((η^(8/3:ℝ):ℝ):ℂ) * Prod.fst (signal a b η χ u X))

lemma reflected (e : Analysis d₀ b B η χ X u) (hx : X ∈ sublevel a η b.g₀) :
    rev P₁ = P₁ := by
  rw [selected_eq e hx]
  have hd := e.run.slice e.run.extended
  obtain ⟨_,_,hq⟩ := hd.sol.size
  have h := Tracks.reflection_axis hq hd.sol.solution.good hd.solved.1 (contains e hx)
  funext i n d
  by_cases hd : d ≤ smallDegree η
  · cases i <;> simp [Fast.projection,truncate,hd,rev,Channel.other,h]
  simp [Fast.projection,truncate,hd,rev]

lemma angular (e : Analysis d₀ b B η χ X u) (hx : X ∈ sublevel a η b.g₀) :
    ∃ A, Gain 2 P₁ A := by
  rw [selected_eq e hx]
  have hd := e.run.slice e.run.extended
  obtain ⟨A,ha,hh⟩ := hd.sol.decay
  have hp := hh _ (axis e.run.shape.valid (contains e hx))
  refine ⟨A,fun i n d => ?_⟩
  by_cases h : d ≤ smallDegree η
  · simpa only [Fast.projection,truncate,ite_eq_left h] using hp i n d
  simp [Fast.projection,truncate,h]
  exact mul_nonneg ha (Cells.sqTail_pos _).le

lemma stable_rev (hp : rev P = P)
    (hs : Small F₀ m₁ r₁ T₀ K c M H B P) (ht : t ∈ Icc 0 T₀) :
    rev (stable a b η χ X P t) = stable a b η χ X P t := by
  apply hs.unique hs.half (Shift.path_rev hs.path) hs.path _ hs.solves ht
  intro i n d hd
  have hv := hs.solves i.other (-n) d hd
  refine ⟨?_,fun s hs' => ?_⟩
  · have he' := congrFun (congrFun (congrFun hp i) n) d
    simpa only [Fast.start,datum,neg_eq_zero,rev,apply_ite,map_zero,
      show conj (P i.other (-n) d) = P i n d from he'] using congrArg conj hv.1
  have hd' := hv.2 _ hs'
  rw [actual_rhs] at hd' ⊢
  have hh := Modulated.rhs_rev a η χ X ((0:ℝ):ℂ)
    ((slow a η s₂ + eps η*s:ℝ):ℂ) (stable a b η χ X P s)
  rw [Complex.conj_ofReal,Complex.conj_ofReal,Modulated.rhs_real] at hh
  simp only [Modulated.rhs_real,AddCircle.coe_zero,add_zero] at hh
  change HasDerivWithinAt _ (fastRhs a η χ X _ (rev (stable a b η χ X P s)) i n d) _ _
  rw [hh]
  exact hd'.star

end Amplify
end DelayedHopf
