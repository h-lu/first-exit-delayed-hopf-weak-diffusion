module

public import HopfSolutions.Proof.ArcFixed
import Mathlib.Tactic.Module

/-! Restoring the factor exp(ℓ ξ log ξ), including both normalizations at zero. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


variable {x : ℝ} {w : ℂ}

def phase (w : ℂ) (x : ℝ) := factor (ell w) (ent x)
def odd (w : ℂ) (i : Side) : Spectrum := fun x => phase w x • hat w i x
def origin (w : ℂ) (i : Side) (x : ℝ) := start w x i + (ell w*ent x) • e

lemma phase_cont (w : ℂ) : Continuous (phase w) := by
  unfold phase factor
  have := ent_cont
  fun_prop

lemma phase_ne (w : ℂ) (x : ℝ) : phase w x ≠ 0 := Complex.exp_ne_zero _

lemma phase_zero (w : ℂ) : phase w 0 = 1 := by simp [phase,ent,factor]
lemma phase_one (w : ℂ) : phase w 1 = 1 := by simp [phase,ent,factor]

lemma phase3 (w : ℂ) (x : ℝ) (p : Plane) :
    phase w (p.1*x)*phase w (p.2*x)*phase w (part p*x) =
      phase w x * factor (a3 w p) x := by
  unfold phase factor a3
  rw [← Complex.exp_add,← Complex.exp_add,← Complex.exp_add,← mul_add,← mul_add,
    ← Complex.ofReal_add,← Complex.ofReal_add,split3]
  push_cast
  ring_nf

lemma phase2 (w : ℂ) (x t : ℝ) :
    phase w (t*x)*phase w ((1-t)*x) = phase w x * factor (a2 w t) x := by
  unfold phase factor a2
  rw [← Complex.exp_add,← Complex.exp_add,← mul_add,← Complex.ofReal_add,split2]
  push_cast
  ring_nf

lemma odd_cont (hw : w ∈ zone) (i : Side) : ContinuousOn (odd w i) (Icc 0 1) :=
  (phase_cont w).continuousOn.smul
    (((hat_regular.ball hw).cont i).comp Complex.continuous_ofReal.continuousOn
      (fun _ hx => disk_unit hx))

lemma odd_shape (hw : w ∈ zone) (i : Side) (hx : x ∈ Icc (0:ℝ) 1) :
    Shape 1 (odd w i x) := ((hat_regular.ball hw).shape i _ (disk_unit hx)).scale _

lemma odd_zero (hw : w ∈ zone) (i : Side) : odd w i 0 = e := by
  rw [odd,phase_zero,Complex.ofReal_zero,hat_zero hw,one_smul]

lemma origin_eq (w : ℂ) (i : Side) (x : ℝ) (n : ℤ) :
    origin w i x n = oddStart w (channel w i) x n := by
  have hs := channel_sum w i
  have hh : line w i = (2*channel w i-1-w)/288 := by
    rw [line]
    linear_combination -hs/288
  rw [origin,start,slope,oddStart,hh,third,ell,ent,Complex.ofReal_mul]
  simp only [add_apply,smul_apply,e,e₃,twin_apply one_pos,twin_apply (by decide : (0:ℤ) < 3)]
  split_ifs <;> first | omega | ring

lemma ent_small (hx : x ∈ Icc (0:ℝ) 1) : Small |ent x| := by
  refine ⟨abs_nonneg _,?_⟩
  rw [abs_of_nonpos (ent_nonpos hx)]
  have : x-1 ≤ ent x := Real.self_sub_one_le_mul_log hx.1
  linarith only [this,hx.1]

lemma phase_est (hw : w ∈ zone) (hx : x ∈ Icc (0:ℝ) 1) :
    ‖phase w x‖ ≤ 1.02 ∧ ‖drift (ell w) (ent x)‖ ≤ 0.017*x*|Real.log x| ∧
    ‖second (ell w) (ent x)‖ ≤ 0.001*x^2*|Real.log x|^2 := by
  have he : ‖(ent x:ℂ)‖ ≤ |ent x| := by rw [Complex.norm_real,Real.norm_eq_abs]
  have hl := (ell_bound hw).trans (by norm_num : (0.01474:ℝ) ≤ 0.0163)
  have eq : |ent x| = x*|Real.log x| := by rw [ent,abs_mul,abs_of_nonneg hx.1]
  refine ⟨(rate_factor (ent_small hx) hl exp3).val _ he,?_,?_⟩
  · apply ((rate_drift (ent_small hx) hl exp3).val _ he).trans
    rw [eq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hx.1)
      (abs_nonneg _)
  apply ((rate_second (ent_small hx) hl exp3).val _ he).trans
  rw [eq,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
    (sq_nonneg _)

end Arc
end DelayedHopf
