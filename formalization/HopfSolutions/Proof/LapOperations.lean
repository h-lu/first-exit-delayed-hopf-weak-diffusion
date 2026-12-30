module

public import HopfSolutions.Proof.LapPair

/-! Linearity, coordinate maps, and the weighted integrability of a transform pair. -/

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

variable {g : ℝ → E} {A : ℂ → E}

lemma damp_norm (γ : ℝ) (f : ℝ → E) (x : ℝ) :
    ‖damp γ f x‖ = Real.exp (-(γ*x))*‖f x‖ := by
  rw [damp,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]

lemma damped_norm (z : ℂ) (f : ℝ → E) (x : ℝ) :
    ‖damped z f x‖ = Real.exp (-(z.re*x))*‖f x‖ := by
  simp [damped,norm_smul,Complex.norm_exp]

namespace Pair
variable (hf : Pair k f F)
include hf

lemma measurable : AEStronglyMeasurable f volume := by
  have ht := (hf.int (show k < k+1 by linarith)).aestronglyMeasurable
  have hu := (show Continuous (fun x : ℝ => Real.exp ((k+1)*x)) by fun_prop)
    |>.aestronglyMeasurable.smul ht
  change AEStronglyMeasurable
    (fun x => Real.exp ((k+1)*x) • damp (k+1) f x) volume at hu
  simpa only [damp,smul_smul,Real.exp_neg,mul_inv_cancel₀ (Real.exp_pos _).ne',one_smul]
    using hu

lemma damped_int (hz : k < z.re) : Integrable (damped z f) :=
  (hf.int hz).norm.mono' ((show Continuous (fun x : ℝ => Complex.exp (-(z*x))) by
    fun_prop).aestronglyMeasurable.smul hf.measurable)
    (Eventually.of_forall fun x => by rw [damped_norm,damp_norm])

lemma add (hg : Pair k g A) : Pair k (fun x => f x+g x) (fun z => F z+A z) := by
  refine ⟨fun x hx => by rw [hf.support hx,hg.support hx,add_zero],
    hf.cont.add hg.cont,fun γ hγ => ?_,fun z hz => ?_⟩
  · unfold damp
    simp_rw [smul_add]
    exact (hf.int hγ).add (hg.int hγ)
  rw [← hf.eq hz,← hg.eq hz,transform]
  simp_rw [damped,smul_add]
  exact integral_add (hf.damped_int hz) (hg.damped_int hz)

lemma sub (hg : Pair k g A) : Pair k (fun x => f x-g x) (fun z => F z-A z) := by
  refine ⟨fun x hx => by rw [hf.support hx,hg.support hx,sub_zero],
    hf.cont.sub hg.cont,fun γ hγ => ?_,fun z hz => ?_⟩
  · unfold damp
    simp_rw [smul_sub]
    exact (hf.int hγ).sub (hg.int hγ)
  rw [← hf.eq hz,← hg.eq hz,transform]
  simp_rw [damped,smul_sub]
  exact integral_sub (hf.damped_int hz) (hg.damped_int hz)

lemma map [CompleteSpace E] [CompleteSpace G] (T : E →L[ℂ] G) :
    Pair k (fun x => T (f x)) (fun z => T (F z)) := by
  refine ⟨fun x hx => by rw [hf.support hx,map_zero], T.continuous.comp_continuousOn hf.cont,
    fun γ hγ => ?_,fun z hz => ?_⟩
  · unfold damp
    simpa only [damp,← Complex.coe_smul,map_smul] using T.integrable_comp (hf.int hγ)
  rw [← hf.eq hz,transform,transform,← T.integral_comp_comm (hf.damped_int hz)]
  simp only [damped,map_smul]
end Pair

end Bromwich
end DelayedHopf
