module

public import HopfSolutions.Proof.LapDerivative
public import Mathlib.Analysis.Convolution

/-! Transform products for continuous bilinear maps on the positive half-line. -/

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

variable {g : ℝ → G} {A : ℂ → G} {q : ℝ → H}

lemma damped_conv (T : E →L[ℂ] G →L[ℂ] H) (f : ℝ → E) (g : ℝ → G) (z : ℂ) :
    damped z (convolution f g T) = convolution (damped z f) (damped z g) T := by
  funext x
  rw [damped,convolution_def,convolution_def,← integral_smul]
  congr 1
  funext v
  simp only [damped,map_smul,smul_apply,smul_smul,← Complex.exp_add]
  congr 2
  push_cast
  ring

lemma damp_as (γ : ℝ) (f : ℝ → E) : damp γ f = damped γ f := by
  funext x
  simp only [damped,damp,← Complex.coe_smul,Complex.ofReal_exp,Complex.ofReal_neg,
    Complex.ofReal_mul]

lemma Pair.conv_interval (hf : Pair k f F) (hg : Pair k g A)
    (T : E →L[ℂ] G →L[ℂ] H) (hx : 0 ≤ x) :
    convolution f g T volume x = ∫ v in (0:ℝ)..x, T (f v) (g (x-v)) := by
  rw [convolution_def,intervalIntegral.integral_of_le hx,← integral_Icc_eq_integral_Ioc]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro v hv
  rw [mem_Icc] at hv
  rcases lt_or_ge v 0 with h|h
  · rw [hf.support h,map_zero,_root_.zero_apply]
  rw [hg.support (sub_neg.mpr (lt_of_not_ge (fun h' => hv ⟨h,h'⟩))),map_zero]

lemma Pair.conv_swap (hf : Pair k f F) (hg : Pair k g A)
    (T : E →L[ℂ] G →L[ℂ] H) (hx : 0 ≤ x) :
    convolution f g T volume x = ∫ v in (0:ℝ)..x, T (f (x-v)) (g v) := by
  rw [convolution_eq_swap,intervalIntegral.integral_of_le hx,← integral_Icc_eq_integral_Ioc]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro v hv
  rcases lt_or_ge v 0 with h|h
  · rw [hg.support h,map_zero]
  rw [hf.support (sub_neg.mpr (lt_of_not_ge (fun h' => hv ⟨h,h'⟩))),map_zero,
    _root_.zero_apply]

lemma Pair.conv_neg (hf : Pair k f F) (hg : Pair k g A)
    (T : E →L[ℂ] G →L[ℂ] H) (hx : x < 0) : convolution f g T volume x = 0 := by
  rw [convolution_def]
  have ht : ∀ t : ℝ, T (f t) (g (x-t)) = 0 := by
    intro t
    rcases lt_or_ge t 0 with h|h
    · rw [hf.support h,map_zero,_root_.zero_apply]
    rw [hg.support (sub_neg.mpr (hx.trans_le h)),map_zero]
  simp_rw [ht,integral_zero]


variable [CompleteSpace E] [CompleteSpace G] [CompleteSpace H]

lemma Pair.product (hf : Pair k f F) (hg : Pair k g A) (T : E →L[ℂ] G →L[ℂ] H)
    (hn : ∀ ⦃x⦄, x < 0 → q x = 0) (hc : ContinuousOn q (Ioi 0))
    (he : ∀ ⦃x⦄, 0 < x → convolution f g T volume x = q x) :
    Pair k q (fun z => T (F z) (A z)) := by
  have hh (z : ℂ) : convolution (damped z f) (damped z g) T volume =ᵐ[volume] damped z q := by
    rw [← damped_conv]
    have hu : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
    filter_upwards [hu] with x hx
    rw [damped,damped]
    rcases lt_or_gt_of_ne hx with h|h
    · rw [hf.conv_neg hg T h,hn h]
    rw [he h]
  refine ⟨hn,hc,fun γ hγ => ?_,fun z hz => ?_⟩
  · rw [damp_as]
    exact ((hf.damped_int (z := γ) hγ).integrable_convolution T
      (hg.damped_int (z := γ) hγ)).congr (hh γ)
  rw [transform,← integral_congr_ae (hh z),integral_convolution T (hf.damped_int hz)
    (hg.damped_int hz),← hf.eq hz,← hg.eq hz]
  rfl

end Bromwich
end DelayedHopf
