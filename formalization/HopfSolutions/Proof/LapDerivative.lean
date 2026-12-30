module

public import HopfSolutions.Proof.LapUnique

/-! Differentiation in the half-plane corresponds to multiplication by frequency. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Bromwich

open Emission

variable {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [NormedAddCommGroup G] [NormedSpace ℂ G]
variable [NormedAddCommGroup H] [NormedSpace ℂ H]
variable {a : Data} {b : Setup} {Y : Inner} {k x y t r s u v α γ δ ε B C K D M L : ℝ}
variable {z w c h : ℂ} {n : ℤ} {F : ℂ → E} {f : ℝ → E} {A : ℂ → Modes} {P Q : Spectrum}

def timesX (f : ℝ → E) (x : ℝ) := (x:ℂ) • f x

lemma Pair.time_bound (hf : Pair k f F) (hα : γ < α) (hz : α < z.re) (x : ℝ) :
    ‖-damped z (timesX f) x‖ ≤ (α-γ)⁻¹*‖damp γ f x‖ := by
  rw [norm_neg,damped_norm,damp_norm,timesX,norm_smul,Complex.norm_real]
  rcases lt_or_ge x 0 with hx|hx
  · simp [hf.support hx]
  have hp := sub_pos.mpr hα
  rw [Real.norm_of_nonneg hx,← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [← div_eq_inv_mul,le_div_iff₀ hp,mul_assoc,mul_comm x]
  have he : (α-γ)*x ≤ Real.exp ((z.re-γ)*x) :=
    (mul_le_mul_of_nonneg_right (by linarith : α-γ ≤ z.re-γ) hx).trans
      (by linarith [Real.add_one_le_exp ((z.re-γ)*x)])
  apply (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans_eq
  rw [← Real.exp_add]
  congr 1
  ring

lemma damped_D (z : ℂ) (x : ℝ) (f : ℝ → E) :
    HasDerivAt (fun w => damped w f x) (-damped z (timesX f) x) z := by
  simpa only [damped,timesX,Pi.neg_apply,one_mul,mul_neg,neg_smul,mul_smul] using
    (((hasDerivAt_id' z).mul_const (x:ℂ)).neg.cexp.smul_const (f x))

lemma Pair.integral_D (hf : Pair k f F) (hz : k < z.re) :
    Integrable (damped z (timesX f)) ∧
    HasDerivAt (transform f) (-transform (timesX f) z) z := by
  obtain ⟨γ,hγ,ht⟩ := exists_between hz
  obtain ⟨α,ha,hs⟩ := exists_between ht
  have hn : {w : ℂ | α < w.re} ∈ 𝓝 z :=
    Complex.continuous_re.continuousAt.preimage_mem_nhds (lt_mem_nhds hs)
  have hm : AEStronglyMeasurable (timesX f) volume :=
    Complex.continuous_ofReal.aestronglyMeasurable.smul hf.measurable
  have hv : AEStronglyMeasurable (damped z (timesX f)) volume :=
    (show Continuous (fun x : ℝ => Complex.exp (-(z*x))) by fun_prop).aestronglyMeasurable.smul hm
  obtain ⟨hh,hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w => damped w f) (F' := fun w x => -damped w (timesX f) x)
    hn (eventually_of_mem hn fun _ hw =>
      (hf.damped_int (hγ.trans (ha.trans hw))).aestronglyMeasurable)
    (hf.damped_int hz) hv.neg (Eventually.of_forall fun x _ hw => hf.time_bound ha hw x)
    ((hf.int hγ).norm.const_mul _) (Eventually.of_forall fun x w _ => damped_D w x f)
  rw [integral_neg] at hd
  exact ⟨by simpa using hh.neg,hd⟩


lemma Pair.diff (hf : Pair k f F) :
    Pair k (timesX f) (fun z => -deriv F z) := by
  refine ⟨fun _ hx => by rw [timesX,hf.support hx,smul_zero],
    Complex.continuous_ofReal.continuousOn.smul hf.cont,fun γ hg => ?_,fun z hz => ?_⟩
  · have ht := (hf.integral_D (z := γ) hg).1
    unfold damped at ht
    unfold damp
    simpa only [← Complex.coe_smul,← Complex.ofReal_mul,← Complex.ofReal_neg,
      ← Complex.ofReal_exp] using ht
  have he : F =ᶠ[𝓝 z] transform f := by
    filter_upwards [Complex.continuous_re.continuousAt.preimage_mem_nhds
      (lt_mem_nhds hz)] with w hw
    exact (hf.eq hw).symm
  rw [((hf.integral_D hz).2.congr_of_eventuallyEq he).deriv,neg_neg]

end Bromwich
end DelayedHopf
