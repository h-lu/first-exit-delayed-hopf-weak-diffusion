module

public import HopfSolutions.Proof.LogWeight

/-! The Arc.phase in the hatted Volterra convolution and its derivative in the upper variable. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace EvenFlow

open Arc


variable {w : ℂ} {x t v : ℝ}

def J (w : ℂ) (x v : ℝ) := Complex.exp (ell w*((ent v+ent (x-v)-ent x : ℝ):ℂ))

lemma J_cont (w : ℂ) : Continuous (fun p : ℝ × ℝ => J w p.1 p.2) := by
  unfold J
  exact (continuous_const.mul (Complex.continuous_ofReal.comp
    (((ent_cont.comp continuous_snd).add (ent_cont.comp (continuous_fst.sub continuous_snd))).sub
      (ent_cont.comp continuous_fst)))).cexp
lemma J_param (x v : ℝ) : Differentiable ℂ (fun w => J w x v) := by
  unfold J ell; fun_prop
lemma J_diag (w : ℂ) (x : ℝ) : J w x x = 1 := by simp [J,ent]
lemma J_phase (w : ℂ) (x v : ℝ) :
    Arc.phase w x * J w x v = Arc.phase w (x-v)*Arc.phase w v := by
  unfold Arc.phase J factor
  rw [← Complex.exp_add,← Complex.exp_add]
  push_cast
  ring_nf

lemma J_scale (w : ℂ) (x t : ℝ) : J w x (x*t) = factor (a2 w t) x := by
  rw [J,mul_comm x t,show x-t*x=(1-t)*x by ring,split2,add_sub_cancel_left,
    factor,a2,Complex.ofReal_mul,mul_assoc]

lemma J_deriv (w : ℂ) (hx : 0 < x) (hv : v < x) :
    HasDerivAt (fun y => J w y v) (J w x v*(ell w*Real.log (1-v/x))) x := by
  have hd : HasDerivAt (fun y => ent v + ent (y-v) - ent y)
      (Real.log (1-v/x)) x := by
    have ha : HasDerivAt ent (Real.log (x-v)+1) (x-v) :=
      Real.hasDerivAt_mul_log (sub_pos.mpr hv).ne'
    have hb : HasDerivAt ent (Real.log x+1) x := Real.hasDerivAt_mul_log hx.ne'
    rw [show 1-v/x=(x-v)/x by rw [sub_div,div_self hx.ne'],
      Real.log_div (sub_pos.mpr hv).ne' hx.ne']
    simpa only [mul_one,add_sub_add_right_eq_sub] using!
      ((ha.comp x ((hasDerivAt_id' x).sub_const v)).const_add (ent v)).sub hb
  exact (hd.ofReal_comp.const_mul (ell w)).cexp

lemma ratio_mem (hx : x ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) x) :
    v/x ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hv.1 hx.1,div_le_one_of_le₀ hv.2 hx.1⟩

lemma recover (hx : x ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) x) : x*(v/x) = v := by
  rcases eq_or_lt_of_le hx.1 with rfl|h
  · rw [le_antisymm hv.2 hv.1,zero_mul]
  exact mul_div_cancel₀ _ h.ne'

lemma J_eq (w : ℂ) (hx : x ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) x) :
    J w x v = factor (a2 w (v/x)) x := by
  rw [← J_scale,recover hx hv]

lemma J_bound (hw : w ∈ zone) (hx : x ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) x) :
    ‖J w x v‖ ≤ 1.011 := by
  rw [J_eq w hx hv]
  exact (rate_factor (real_small hx) (a2_bound hw (ratio_mem hx hv)) exp2).val _
    (by rw [Complex.norm_real,Real.norm_of_nonneg hx.1])

lemma J_drift (hw : w ∈ zone) (hx : x ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) x) :
    ‖J w x v-1‖ ≤ 0.011*x := by
  rw [J_eq w hx hv]
  exact ((rate_drift (real_small hx) (a2_bound hw (ratio_mem hx hv)) exp2).val (x:ℂ)
    (by rw [Complex.norm_real,Real.norm_of_nonneg hx.1])).trans
      (mul_le_mul_of_nonneg_right (by norm_num) hx.1)

lemma J_unit (hw : ‖w‖ = 1) (hx : x ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) x) :
    ‖J w x v‖ ≤ 1 := by
  rw [J_eq w hx hv,factor,Complex.norm_exp,Real.exp_le_one_iff,a2,Complex.mul_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_re,Complex.ofReal_im,Complex.ofReal_im,
    mul_zero,mul_zero,sub_zero,sub_zero]
  have ht := ratio_mem hx hv
  apply mul_nonpos_of_nonpos_of_nonneg _ hx.1
  apply mul_nonpos_of_nonneg_of_nonpos _ (add_nonpos (ent_nonpos ht)
    (ent_nonpos (reflect_time ht)))
  have h := Complex.abs_re_le_norm w
  rw [hw] at h
  have hd : ell w = (1+w)/((96:ℝ):ℂ) := by norm_num [ell]
  rw [hd,Complex.div_ofReal_re,Complex.add_re,Complex.one_re]
  exact div_nonneg (by linarith only [(abs_le.mp h).1]) (by norm_num)

end EvenFlow
end DelayedHopf
