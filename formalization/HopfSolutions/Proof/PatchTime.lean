module

public import HopfSolutions.Proof.PatchForce
public import HopfSolutions.Proof.CompareResidual

/-! Physical time differentiation of a finite synthesis on the band. -/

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

def tick (a : Data) (b : Setup) (η χ : ℝ) (X : Space) (s : ℝ) :=
  (s-fromVertex a b η χ X 0)/eps η

local notation "t₁" => (tick a b η χ X)

lemma tick_vertex (he : 0 < η) (a b χ X t) :
    tick a b η χ X (fromVertex a b η χ X t) = t := by
  simp [tick,fromVertex,mul_div_cancel_left₀ _ (pow_pos he 4).ne',eps]

lemma vertex_tick (he : 0 < η) (a b χ X s) :
    fromVertex a b η χ X (tick a b η χ X s) = s := by
  rw [tick,fromVertex,mul_div_cancel₀ _ (show eps η ≠ 0 by exact (pow_pos he 4).ne')]
  simp [fromVertex]

lemma slope (he : 0 < η) (a b χ X) : StrictMono (fromVertex a b η χ X) :=
  fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left h (pow_pos he 4)) _

lemma tick_in (he : 0 < η) (hs : s ∈ Icc (s₁ 0) (s₁ T)) : t₁ s ∈ Icc 0 T := by
  have h := slope he a b χ X
  rw [mem_Icc,← h.le_iff_le,← h.le_iff_le (a := t₁ s),vertex_tick he]
  exact hs

lemma partial_deriv (g₁ : Run a b η χ X S m P T U) (ht : t ∈ Icc 0 T) (Z) :
    HasDerivAt (fun y => draw m N₁ X (U y) Z)
      (partialSum S m N₁ X (R₁ t (U t)) Z) t := by
  simp_rw [finite (g₁.kept _)]
  apply HasDerivAt.fun_sum
  intro n hn
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro d hd
  exact (g₁.deriv t ht .direct n hn d (Nat.le_of_lt_succ (Finset.mem_range.mp hd))).mul_const _

def path (a : Data) (b : Setup) (η χ : ℝ) (X : Space) (m : ℕ)
    (U : ℝ → Jet) (s : ℝ) := draw m (N a η) X (U (tick a b η χ X s))

def velocity (a : Data) (b : Setup) (η χ : ℝ) (X : Space) (S : Finset ℤ) (m : ℕ)
    (U : ℝ → Jet) (s Z : ℝ) :=
  let t := tick a b η χ X s
  (1/eps η:ℝ) • partialSum S m (N a η) X (force a b η χ X t (U t)) Z

lemma path_deriv (he : 0 < η) (g₁ : Run a b η χ X S m P T U)
    (hs : s ∈ Icc (s₁ 0) (s₁ T)) (Z) :
    HasDerivAt (fun y => path a b η χ X m U y Z)
      (velocity a b η χ X S m U s Z) s :=
  (partial_deriv g₁ (tick_in he hs) Z).scomp s
    (((hasDerivAt_id' s).sub_const (s₁ 0)).div_const (eps η))

end Patch
end DelayedHopf
