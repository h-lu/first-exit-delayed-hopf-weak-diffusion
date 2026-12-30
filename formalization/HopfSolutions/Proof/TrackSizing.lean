module

public import HopfSolutions.Proof.TrackCoefficients

/-! Finite coefficient bounds, with an explicit quadratic lower bound for high-frequency damping. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Tracks

open Passage Cells

variable {a : Data} {x y s r k c L M C D : ℝ} {v q z : ℂ} {f g : ℂ → ℂ}
variable {i : Channel} {n : ℤ} {d m : ℕ} {u w : Jet} {U V : ℂ → Jet} {S : Set ℂ}
variable {P : Problem}
variable {η χ A E : ℝ} {X : Space} {F : Trace}
variable {b : Coeff} {K : ℝ}

structure Size (a : Data) (x y : ℝ) (b : Coeff) (c K : ℝ) : Prop where
  valid : a.Valid
  damp : 0 < c
  pos : 0 < K
  re : ∀ i n, c*freq n^2 ≤ (b.heat i n).re
  heat : ∀ i n, ‖b.heat i n‖ ≤ K*freq n^2
  diag : ∀ z ∈ triangle a x y, ∀ i n, ‖b.diag z i n‖ ≤ K
  time : ∀ i n, ‖b.time i n‖ ≤ K
  first : ∀ i n d, d ≤ b.m → ‖b.first i n d‖ ≤ K*freq n
  second : ∀ i n d, d ≤ b.m → ‖b.second i n d‖ ≤ K
  cub : ∀ i n, ‖b.cub i n‖ ≤ K
  feed : ∀ i d, d ≤ b.m → ‖b.feed i d‖ ≤ K

lemma low_heat (ha : a.Valid) (he : 0 < η) (hn : 0 < N a η) (χ : ℝ) (X : Space) (m : ℕ) :
    ∃ c > (0:ℝ), ∀ i n, c*freq n^2 ≤ ((params a η χ X m).heat i n).re := by
  let t := a.D*a.p*η^3*(N a η:ℝ)^2
  have hd := ha.D_pos
  have hp := ha.p_pos
  have hN : (0:ℝ) < N a η := by exact_mod_cast hn
  have ht : 0 < t := by unfold t; positivity
  let u := min 1 t
  have hu : 0 < u := lt_min zero_lt_one ht
  refine ⟨u/2,half_pos hu,fun i n => ?_⟩
  rw [heat_re]
  change _ ≤ 1+t*(n:ℝ)^2
  have hl : freq n ^ 2 ≤ 2*(1+(n:ℝ)^2) := by
    unfold freq
    nlinarith [sq_abs (n:ℝ),sq_nonneg (1-|(n:ℝ)|)]
  linarith [mul_le_mul_of_nonneg_left hl hu.le,show u ≤ 1 from min_le_left ..,
    mul_le_mul_of_nonneg_right (show u ≤ t from min_le_right ..) (sq_nonneg (n:ℝ))]

lemma finite_bound (f : Channel → ℕ → ℝ) (m : ℕ) :
    ∃ K > (0:ℝ), ∀ i d, d ≤ m → f i d ≤ K := by
  let g := fun d => |f .direct d| + |f .reflected d|
  have hg (d) : 0 ≤ g d := add_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨1+∑ d ∈ Finset.range (m+1), g d,
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun d _ => hg d),?_⟩
  intro i d hd
  have he := Finset.single_le_sum (f := g) (fun d _ => hg d)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))
  apply le_trans _ (he.trans (le_add_of_nonneg_left zero_le_one))
  cases i <;> unfold g <;> linarith [le_abs_self (f .direct d),le_abs_self (f .reflected d),
    abs_nonneg (f .direct d),abs_nonneg (f .reflected d)]

def mass (b : Coeff) (i : Channel) (n : ℤ) (d : ℕ) :=
  ‖b.value i n‖ + ‖b.time i n‖ + ‖b.first i n d‖ +
  ‖b.second i n d‖ + ‖b.cub i n‖ + ‖b.feed i d‖ + ‖b.heat i n - 1‖

lemma mass_nn (b : Coeff) (i n d) : 0 ≤ mass b i n d := by unfold mass; positivity

lemma mass_bound (b : Coeff) : ∃ M > (0:ℝ), ∀ i n d, (n = 0 ∨ n = 1) → d ≤ b.m →
    ‖b.value i n‖ ≤ M ∧ ‖b.time i n‖ ≤ M ∧ ‖b.first i n d‖ ≤ M ∧
    ‖b.second i n d‖ ≤ M ∧ ‖b.cub i n‖ ≤ M ∧ ‖b.feed i d‖ ≤ M ∧ ‖b.heat i n - 1‖ ≤ M := by
  obtain ⟨M,hM,h⟩ := finite_bound (fun i d => mass b i 0 d + mass b i 1 d) b.m
  refine ⟨M,hM,fun i n d hn hd => ?_⟩
  have hb : mass b i n d ≤ M := by
    apply le_trans _ (h i d hd)
    rcases hn with rfl|rfl
    · exact le_add_of_nonneg_right (mass_nn ..)
    · exact le_add_of_nonneg_left (mass_nn ..)
  unfold mass at hb
  clear h
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;>
    linarith only [hb,norm_nonneg (b.value i n),norm_nonneg (b.time i n),
      norm_nonneg (b.first i n d),norm_nonneg (b.second i n d),norm_nonneg (b.cub i n),
      norm_nonneg (b.feed i d),norm_nonneg (b.heat i n-1)]

end Tracks
end DelayedHopf
