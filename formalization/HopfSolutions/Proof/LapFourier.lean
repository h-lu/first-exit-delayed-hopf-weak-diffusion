module

public import HopfSolutions.Proof.LapSupport

/-! The factor two pi in the Fourier convention and continuity of the recovered function. -/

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

open scoped FourierTransform

def samples (F : ℂ → E) (γ v : ℝ) := F (vertical γ (2*π*v))
def damp (γ : ℝ) (f : ℝ → E) (x : ℝ) := Real.exp (-(γ*x)) • f x
def damped (z : ℂ) (f : ℝ → E) (x : ℝ) := Complex.exp (-(z*x)) • f x
def transform (f : ℝ → E) (z : ℂ) := ∫ x, damped z f x

lemma fourier_transform (γ : ℝ) (f : ℝ → E) (v : ℝ) :
    𝓕 (damp γ f) v = transform f (vertical γ (2*π*v)) := by
  rw [Real.fourier_real_eq_integral_exp_smul,transform]
  congr 1
  funext x
  rw [damp,damped,← Complex.coe_smul,smul_smul,Complex.ofReal_exp,← Complex.exp_add]
  unfold vertical
  push_cast
  ring_nf

lemma inverse_fourier (γ : ℝ) (F : ℂ → E) (x : ℝ) :
    𝓕⁻ (samples F γ) x = (2*π:ℝ)⁻¹ • ∫ v, rotate F γ x v := by
  rw [Real.fourierInv_eq]
  have he := Measure.integral_comp_mul_left (rotate F γ x) (2*π)
  rw [abs_of_pos (by positivity : (0:ℝ)<(2*π)⁻¹)] at he
  rw [← he]
  congr 1
  funext v
  rw [Circle.smul_def,Real.fourierChar_apply,Real.inner_apply,samples,rotate]
  push_cast
  ring_nf

lemma Admissible.damp_eq (hF : Admissible k B F) (hg : k < γ) :
    damp γ (recover k F) = 𝓕⁻ (samples F γ) := by
  ext x
  rw [damp,hF.recover_eq hg,inverse_eq,inverse_fourier,smul_smul,Real.exp_neg,
    ← mul_div_assoc,inv_mul_cancel₀ (Real.exp_pos _).ne',one_div]

lemma Admissible.samples_int (hF : Admissible k B F) (hg : k < γ) :
    Integrable (samples F γ) :=
  (hF.integrable hg).comp_mul_left' (by positivity : 2*π ≠ 0)

lemma fourier_cont (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf

lemma Admissible.recover_cont (hF : Admissible k B F) :
    Continuous (recover k F) := by
  have he : Continuous (damp (k+1) (recover k F)) := by
    rw [hF.damp_eq (by linarith),Real.fourierInv_eq_fourier_comp_neg]
    exact fourier_cont (hF.samples_int (by linarith)).comp_neg
  have hh := (show Continuous (fun x : ℝ => Real.exp ((k+1)*x)) by fun_prop).smul he
  change Continuous (fun x => Real.exp ((k+1)*x) • damp (k+1) (recover k F) x) at hh
  simpa only [damp,smul_smul,Real.exp_neg,mul_inv_cancel₀ (Real.exp_pos _).ne',one_smul]
    using hh

end Bromwich
end DelayedHopf
