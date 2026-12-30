module

public import HopfSolutions.Proof.TrackProblem
public import HopfSolutions.Proof.ArcLimit

/-! Convergence and uniqueness for the infinite family of damped transport integrals. -/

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

namespace Problem
def it (P : Problem) (a : Data) (x : ℝ) (j : ℕ) := (P.step a x)^[j] 0

def sol (P : Problem) (a : Data) (x : ℝ) : ℂ → Jet :=
  fun z i n d => limUnder atTop (fun j => P.it a x j z i n d)

lemma succ (P : Problem) (a : Data) (x : ℝ) (j : ℕ) :
    P.it a x (j+1) = P.step a x (P.it a x j) := Function.iterate_succ_apply' ..
end Problem

namespace Ready
variable (h : Ready a x y P c L)
include h

lemma it_good (j : ℕ) : Good (triangle a x y) (P.it a x j) := by
  induction j with
  | zero => exact good_zero _
  | succ j ih => rw [Problem.succ]; exact h.next ih

lemma speed : ∃ M ≥ (0:ℝ), ∀ j, Near a x y (rate c L) (M*(1/2:ℝ)^j)
    (P.it a x j) (P.it a x (j+1)) := by
  obtain ⟨M,hM,hm⟩ := (h.it_good 0).near (h.it_good 1) (rate_nn h.damp L)
  refine ⟨M,hM,fun j => ?_⟩
  induction j with
  | zero => simpa using hm
  | succ j ih =>
    have hu := h.half (h.it_good j) (h.it_good (j+1)) (by positivity) ih
    rw [← Problem.succ,← Problem.succ _ _ _ (j+1)] at hu
    rw [show M*(1/2:ℝ)^(j+1) = M*(1/2:ℝ)^j/2 by rw [pow_succ]; ring]
    exact hu

lemma convergence (i : Channel) (n : ℤ) (d : ℕ) :
    TendstoUniformlyOn (fun j z => P.it a x j z i n d) (fun z => P.sol a x z i n d) atTop
      (triangle a x y) := by
  obtain ⟨M,hM,hm⟩ := h.speed
  apply Arc.geometric_limit (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    (B := M*pace x (rate c L) y*sqTail n)
  intro z hz j
  rw [dist_eq_norm]
  apply (hm j z hz i n d).trans
  have ht := pace_le (x := x) (rate_nn h.damp L) hz.2.1
  linarith only [mul_le_mul_of_nonneg_right ht
    (show 0 ≤ M*(1/2:ℝ)^j*sqTail n by have := sqTail_pos n; positivity)]

lemma close : ∃ M ≥ (0:ℝ), ∀ j, Near a x y (rate c L) (M*(1/2:ℝ)^j)
    (P.it a x j) (P.sol a x) := by
  obtain ⟨M,hM,hm⟩ := h.speed
  refine ⟨2*M,by positivity,fun j z hz i n d => ?_⟩
  have hd (l : ℕ) : dist (P.it a x l z i n d) (P.it a x (l+1) z i n d) ≤
      M*pace x (rate c L) z.re*sqTail n*(1/2:ℝ)^l := by
    rw [dist_eq_norm]; exact (hm l z hz i n d).trans_eq (by ring)
  simp only [Pi.sub_apply,← dist_eq_norm]
  exact (dist_le_of_le_geometric_of_tendsto _ _ one_half_lt_one hd
    ((h.convergence i n d).tendsto_at hz) j).trans_eq (by ring)

lemma good : Good (triangle a x y) (P.sol a x) := by
  obtain ⟨M,hM,hm⟩ := h.close
  have hs : Near a x y (rate c L) M (P.sol a x) (P.it a x 0) := by
    intro z hz i n d
    simpa only [Pi.sub_apply,norm_sub_rev (P.sol a x z i n d),pow_zero,mul_one] using
      (show ‖P.sol a x z i n d - P.it a x 0 z i n d‖ ≤ _ from
        (norm_sub_rev ..).le.trans (hm 0 z hz i n d))
  exact hs.good (rate_nn h.damp L) hM (fun i n d =>
    (h.convergence i n d).continuousOn (Frequently.of_forall fun j => (h.it_good j).cont i n d))
    (h.it_good 0)

theorem solves : P.Solves a x y (P.sol a x) := by
  obtain ⟨M,hM,hm⟩ := h.close
  refine ⟨h.good,fun z hz => ?_⟩
  funext i n d
  have hd (j : ℕ) : ‖P.sol a x z i n d-P.step a x (P.sol a x) z i n d‖ ≤
      (M*pace x (rate c L) z.re*sqTail n)*(1/2:ℝ)^j := by
    have ht := h.half (h.it_good j) h.good (by positivity) (hm j)
    rw [← Problem.succ] at ht
    refine (norm_sub_le_norm_sub_add_norm_sub _ (P.it a x (j+1) z i n d) _).trans ((add_le_add
      ((norm_sub_rev ..).le.trans (hm (j+1) z hz i n d)) (ht z hz i n d)).trans ?_)
    rw [pow_succ]; exact le_of_eq (by ring)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hf := ht.const_mul (M*pace x (rate c L) z.re*sqTail n)
  rw [mul_zero] at hf
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (ge_of_tendsto hf
    (Eventually.of_forall hd)) (norm_nonneg _)))

theorem unique (hu : P.Solves a x y U) (hv : P.Solves a x y V) : EqOn U V (triangle a x y) := by
  obtain ⟨M,hM,hm⟩ := hu.1.near hv.1 (rate_nn h.damp L)
  have hd (j : ℕ) : Near a x y (rate c L) (M*(1/2:ℝ)^j) U V := by
    induction j with
    | zero => simpa using hm
    | succ j ih =>
      intro z hz
      rw [hu.2 hz,hv.2 hz,show M*(1/2:ℝ)^(j+1) = M*(1/2:ℝ)^j/2 by rw [pow_succ]; ring]
      exact h.half hu.1 hv.1 (by positivity) ih z hz
  intro z hz
  funext i n d
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  apply sub_eq_zero.mp
  refine norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))
  have hh := ((ht.const_mul M).mul_const (pace x (rate c L) z.re)).mul_const (sqTail n)
  rw [mul_zero,zero_mul,zero_mul] at hh
  exact ge_of_tendsto hh (Eventually.of_forall fun j => hd j z hz i n d)

end Ready

end Tracks
end DelayedHopf
