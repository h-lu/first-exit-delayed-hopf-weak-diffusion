module

public import HopfSolutions.Proof.CarrierODE
public import HopfSolutions.Proof.FlowLimit

/-! The real carrier variable is the negative of the product time. This file keeps the full complex exponent. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Carrier


def r (a : Data) (t : ℝ) := Real.exp (2*a.M*t) / (2*a.M)
def inv (a : Data) (s : ℝ) := Real.log (2*a.M*s) / (2*a.M)
def factor (a : Data) (t : ℝ) := Complex.exp (a.lam*t)
def undo (a : Data) (t : ℝ) := Complex.exp (-a.lam*t)

variable {a : Data} {s t : ℝ}

lemma r_pos (ha : a.Valid) (t : ℝ) : 0 < r a t := div_pos (Real.exp_pos _) (mul_pos zero_lt_two ha.M_pos)
lemma inv_r (ha : a.Valid) (t : ℝ) : inv a (r a t) = t := by
  have h := (mul_pos zero_lt_two ha.M_pos).ne'
  rw [inv,r,mul_div_cancel₀ _ h,Real.log_exp,mul_div_cancel_left₀ _ h]

lemma r_inv (ha : a.Valid) (hs : 0 < s) : r a (inv a s) = s := by
  have h := mul_pos zero_lt_two ha.M_pos
  rw [r,inv,mul_div_cancel₀ _ h.ne',Real.exp_log (mul_pos h hs),mul_div_cancel_left₀ _ h.ne']

lemma r_tendsto (ha : a.Valid) : Tendsto (r a) atBot (𝓝[>] 0) := by
  have hm := mul_pos zero_lt_two ha.M_pos
  have h := (tendsto_const_mul_atBot_of_pos hm).mpr (tendsto_id : Tendsto (fun t : ℝ => t) atBot atBot)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall (r_pos ha)⟩
  unfold r
  simpa [Function.comp_def] using (Real.tendsto_exp_atBot.comp h).div_const (2*a.M)

lemma inv_tendsto (ha : a.Valid) : Tendsto (inv a) (𝓝[>] 0) atBot := by
  have hm := mul_pos zero_lt_two ha.M_pos
  have h : Tendsto (fun s => 2*a.M*s) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using eta_tendsto.const_mul (2*a.M),
      eventually_mem_nhdsWithin.mono fun _ e => mul_pos hm e⟩
  exact (Real.tendsto_log_nhdsGT_zero.comp h).atBot_div_const hm

lemma r_deriv (ha : a.Valid) (t : ℝ) : HasDerivAt (r a) (Real.exp (2*a.M*t)) t := by
  have h := (((hasDerivAt_id' t).const_mul (2*a.M)).exp).div_const (2*a.M)
  rw [mul_one,mul_div_cancel_right₀ _ (mul_pos zero_lt_two ha.M_pos).ne'] at h
  exact h

lemma inv_deriv (ha : a.Valid) (hs : 0 < s) :
    HasDerivAt (inv a) ((2*a.M*s)⁻¹) s := by
  have hm := mul_pos zero_lt_two ha.M_pos
  have h := (((hasDerivAt_id' s).const_mul (2*a.M)).log (mul_pos hm hs).ne').div_const (2*a.M)
  unfold inv
  convert h using 1
  field_simp [ha.M_pos.ne']

lemma norm_factor (a : Data) (t : ℝ) : ‖factor a t‖ = Real.exp (a.M*t) := by
  simp [factor,Complex.norm_exp,Data.lam]

lemma norm_factor_sq (a : Data) (t : ℝ) : ‖factor a t‖ ^ 2 = Real.exp (2*a.M*t) := by
  rw [norm_factor,sq,← Real.exp_add,← two_mul,mul_assoc]

lemma factor_deriv (a : Data) (t : ℝ) : HasDerivAt (factor a) (factor a t * a.lam) t := by
  unfold factor
  simpa using ((hasDerivAt_id' t).ofReal_comp.const_mul a.lam).cexp

lemma undo_deriv (a : Data) (t : ℝ) : HasDerivAt (undo a) (undo a t * -a.lam) t := by
  unfold undo
  simpa using ((hasDerivAt_id' t).ofReal_comp.const_mul (-a.lam)).cexp

lemma undo_factor (a : Data) (t : ℝ) : undo a t * factor a t = 1 := by
  rw [undo,factor,← Complex.exp_add,neg_mul,neg_add_cancel,Complex.exp_zero]

lemma factor_undo (a : Data) (t : ℝ) : factor a t * undo a t = 1 :=
  (mul_comm _ _).trans (undo_factor a t)

lemma exp_inv (ha : a.Valid) (hs : 0 < s) : Real.exp (2*a.M*inv a s) = 2*a.M*s := by
  have hm := mul_pos zero_lt_two ha.M_pos
  rw [inv,mul_div_cancel₀ _ hm.ne',Real.exp_log (mul_pos hm hs)]

lemma product_eq (a : Data) (t : ℝ) : productTime a t = -(r a t:ℂ) := by
  unfold productTime r
  rw [neg_div]
  push_cast
  rfl

end Carrier
end DelayedHopf
