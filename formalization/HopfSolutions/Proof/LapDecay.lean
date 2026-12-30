module

public import HopfSolutions.Proof.SendReverse
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Vertical majorants for absolutely convergent inverse transforms. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Bromwich

open Emission

variable {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
variable [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
variable {a : Data} {b : Setup} {Y : Inner} {k x y t r s u v α γ δ ε B C K D M L : ℝ}
variable {z w c h : ℂ} {n : ℤ} {F : ℂ → E} {f : ℝ → E} {A : ℂ → Modes} {P Q : Spectrum}

def profile (v : ℝ) := (1+‖v‖)^(-(11/8):ℝ)

lemma profile_int : Integrable profile := integrable_one_add_norm (by norm_num)

def lineBound (B γ v : ℝ) := B*2^(11/8:ℝ)/γ^(11/8:ℝ) * profile (v/γ)

lemma lineBound_int (hg : 0 < γ) (B : ℝ) : Integrable (lineBound B γ) :=
  (profile_int.comp_div hg.ne').const_mul _

lemma profile_nn (v : ℝ) : 0 ≤ profile v := by unfold profile; positivity

def verticalCost (B : ℝ) := B*2^(11/8:ℝ) * (∫ v, profile v)

lemma verticalCost_nn (hb : 0 ≤ B) : 0 ≤ verticalCost B :=
  mul_nonneg (by positivity) (integral_nonneg profile_nn)

lemma line_integral (hg : 0 < γ) (B : ℝ) :
    (∫ v, lineBound B γ v) = verticalCost B / γ^(3/8:ℝ) := by
  unfold lineBound verticalCost
  rw [integral_const_mul,Measure.integral_comp_div,abs_of_pos hg,smul_eq_mul,
    show (11/8:ℝ) = 3/8+1 by norm_num,Real.rpow_add_one hg.ne']
  field_simp

lemma line_majorant (hg : 0 < γ) (hb : 0 ≤ B) (v : ℝ) :
    B/‖vertical γ v‖^(11/8:ℝ) ≤ lineBound B γ v := by
  have hp := (show γ ≤ ‖vertical γ v‖ by simpa using Complex.re_le_norm (vertical γ v))
  have hv : ‖v‖ ≤ ‖vertical γ v‖ := by
    simpa [Real.norm_eq_abs] using Complex.abs_im_le_norm (vertical γ v)
  have he := hg.trans_le hp
  have hh : γ*(1+‖v/γ‖) ≤ 2*‖vertical γ v‖ := by
    rw [norm_div,Real.norm_of_nonneg hg.le,mul_add,mul_div_cancel₀ _ hg.ne']
    linarith
  unfold lineBound profile
  rw [Real.rpow_neg (by positivity),← div_eq_mul_inv,div_div,
    ← Real.mul_rpow hg.le (by positivity)]
  apply le_trans _ (div_le_div_of_nonneg_left (by positivity)
    (by positivity : 0 < (γ*(1+‖v/γ‖))^(11/8:ℝ))
    (Real.rpow_le_rpow (by positivity) hh (by norm_num)))
  rw [Real.mul_rpow (by norm_num) he.le]
  exact le_of_eq (by field_simp)

end Bromwich
end DelayedHopf
