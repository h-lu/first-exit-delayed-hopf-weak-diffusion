module

public import HopfSolutions.Proof.ArcPhase
import Mathlib.Tactic.Module

/-! Sum-norm control at the origin with a single logarithm for the high-frequency terms. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


variable {w : ℂ} {x : ℝ}

def remPhase (w : ℂ) (i : Side) (x : ℝ) :=
  phase w x • residual w (hat w) i x +
  drift (ell w) (ent x) • ((x:ℂ) • slope w i)

lemma phase_split (w : ℂ) (i : Side) (x : ℝ) :
    odd w i x - origin w i x = remPhase w i x + second (ell w) (ent x) • e := by
  unfold odd origin remPhase residual start phase second drift
  module

lemma real_small (hx : x ∈ Icc (0:ℝ) 1) : Small x := ⟨hx.1,by linarith only [hx.2]⟩

lemma remPhase_bound (hw : w ∈ zone) (i : Side) (hx : x ∈ Icc (0:ℝ) 1) :
    ‖remPhase w i x‖ ≤ x^2*(0.1+0.1*|Real.log x|) := by
  have hn : ‖(x:ℂ)‖ = x := by rw [Complex.norm_real,Real.norm_of_nonneg hx.1]
  have hr := ((hat_regular.ball hw).rest i (real_small hx)).val _ hn.le
  obtain ⟨ha,hb,_⟩ := phase_est hw hx
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul,norm_smul,hn]
  apply (add_le_add (mul_le_mul ha hr (norm_nonneg _) (by norm_num))
    (mul_le_mul hb (mul_le_mul_of_nonneg_left (slope_norm hw i) hx.1)
      (mul_nonneg hx.1 (norm_nonneg _)) ((norm_nonneg _).trans hb))).trans
  linarith only [sq_nonneg x,mul_nonneg (sq_nonneg x) (abs_nonneg (Real.log x))]

lemma origin_full (hw : w ∈ zone) (i : Side) (hx : x ∈ Icc (0:ℝ) 1) :
    ‖odd w i x-origin w i x‖ ≤ x^2*(1+|Real.log x|^2) := by
  rw [phase_split]
  apply (norm_add_le ..).trans
  rw [norm_smul,e_norm]
  apply (add_le_add (remPhase_bound hw i hx)
    (mul_le_mul_of_nonneg_right (phase_est hw hx).2.2 (by norm_num))).trans
  linarith only [sq_nonneg x,mul_nonneg (sq_nonneg x) (sq_nonneg (|Real.log x|-1)),
    mul_nonneg (sq_nonneg x) (sq_nonneg |Real.log x|)]

lemma origin_tail (hw : w ∈ zone) (i : Side) (hx : x ∈ Icc (0:ℝ) 1) :
    ‖high (odd w i x-origin w i x)‖ ≤ x^2*(1+|Real.log x|) := by
  rw [phase_split,map_add,map_smul,high_e,smul_zero,add_zero]
  apply ((high_norm _).trans (remPhase_bound hw i hx)).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith only [abs_nonneg (Real.log x)]

lemma high_diff (a : Modes) (w : ℂ) (i : Side) (x : ℝ) :
    ‖high (a-origin w i x)‖ =
      ∑' n : ℤ, if 3 ≤ |n| then ‖a n-oddStart w (channel w i) x n‖ else 0 := by
  rw [norm_eq]
  apply tsum_congr
  intro n
  rw [high_apply,sub_apply,origin_eq]
  split <;> simp

lemma odd_origin (hw : w ∈ zone) (i : Side) :
    OddOrigin w (channel w i) (odd w i) := by
  refine ⟨fun n => by rw [odd_zero hw,e,twin_apply one_pos],1,one_pos,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 from one_pos))] with x hx hx'
  have h : x ∈ Icc (0:ℝ) 1 := ⟨le_of_lt hx,le_of_lt hx'⟩
  rw [one_mul,← high_diff]
  refine ⟨fun n _ => ?_,origin_tail hw i h⟩
  rw [← origin_eq,← sub_apply]
  exact (coord _ _).trans (origin_full hw i h)

end Arc
end DelayedHopf
