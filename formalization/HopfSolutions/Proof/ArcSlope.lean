module

public import HopfSolutions.Proof.ArcExp
import Mathlib.Tactic.Module

/-! Constant and first degree coefficients of the odd integral operator. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


variable {w : ℂ}

def base := (1/3:ℂ) • linear e
def ls (w : ℂ) (i : Side) := (1/3:ℂ) • linear (slope w i)

def localSlope (w : ℂ) (i : Side) (p : Plane) :=
  (p.1:ℂ) • ls w i + (p.2:ℂ) • ls w i + (part p:ℂ) • ls w i.other

def first (w : ℂ) (i : Side) :=
  (-(2/3:ℂ)*ell w) • base + (1/3:ℂ) • (ls w i + ls w i + ls w i.other)

lemma base_eq : base = e + (1/3:ℂ) • e₃ := by
  rw [base,linear,e_cube]
  module

lemma base_P : P base = e := by simp [base_eq,P_e,P_e₃]
lemma base_high : high base = (1/3:ℂ) • e₃ := by simp [base_eq,high_e,high_e₃]

lemma slope_P (w : ℂ) (i : Side) : P (slope w i) = line w i • e := by
  simp [slope,P_e,P_e₃]

lemma slope_high (w : ℂ) (i : Side) : high (slope w i) = third w i • e₃ := by
  simp [slope,high_e,high_e₃]

lemma ls_eq (w : ℂ) (i : Side) : ls w i =
    (1/3:ℂ) • (line w i • ((3:ℂ) • e + e₃) +
      third w i • (e+(2:ℂ) • e₃+twin 5)) := by
  rw [ls,slope,linear,map_add,map_smul,map_smul,e_cube,← lin_e₃]
  rfl

lemma first_P (w : ℂ) (i : Side) : P (first w i) = P (slope w i) := by
  simp only [first,map_add,map_smul,base_P,ls_eq,P_e,P_e₃,P_twin (by decide : (1:ℤ)<5),
    slope_P,line_neg,smul_zero,add_zero,ell,← channel_sum w i]
  unfold line third
  module

lemma first_high (w : ℂ) (i : Side) : high (first w i-slope w i) =
    ((-2*ell w + line w i - 5*third w i + 2*third w i.other)/9) • e₃ +
    ((2*third w i + third w i.other)/9) • twin 5 := by
  simp only [map_sub,first,map_add,map_smul,base_high,ls_eq,high_e,high_e₃,
    high_twin (by decide : (3:ℤ)≤5),slope_high,line_neg,smul_zero,zero_add]
  module


lemma first_error (hw : w ∈ zone) (i : Side) :
    ‖high (first w i-slope w i)‖ ≤ 2*0.051 := by
  rw [first_high]
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul,e₃_norm,twin_norm (by decide),norm_div,norm_div,Complex.norm_ofNat]
  have h₁ := norm_add_le (-2*ell w + line w i - 5*third w i) (2*third w i.other)
  have h₂ := norm_sub_le (-2*ell w + line w i) (5*third w i)
  have h₃ := norm_add_le (-2*ell w) (line w i)
  have h₄ := norm_add_le (2*third w i) (third w i.other)
  simp only [norm_mul,norm_neg,Complex.norm_ofNat] at h₁ h₂ h₃ h₄
  linarith only [h₁,h₂,h₃,h₄,third_bound hw i,third_bound hw i.other,line_bound hw i,ell_bound hw]

lemma slope_P_bound (hw : w ∈ zone) (i : Side) :
    ‖P (slope w i)‖ ≤ 2*0.00695 := by
  rw [slope_P,norm_smul,e_norm]
  linarith only [line_bound hw i]

lemma slope_high_bound (hw : w ∈ zone) (i : Side) :
    ‖high (slope w i)‖ ≤ 2*0.04168 := by
  rw [slope_high,norm_smul,e₃_norm]
  linarith only [third_bound hw i]

lemma ls_P (hw : w ∈ zone) (i : Side) : ‖P (ls w i)‖ ≤ 2*0.02085 := by
  rw [ls,map_smul,norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  linarith only [lin_low (slope_shape w i),slope_P_bound hw i,slope_high_bound hw i]

lemma ls_high (hw : w ∈ zone) (i : Side) : ‖high (ls w i)‖ ≤ 2*0.044 := by
  rw [ls_eq,map_smul,map_add,map_smul,map_smul,map_add,map_smul,high_e,high_e₃,
    smul_zero,zero_add,map_add,map_add,map_smul,high_e,high_e₃,high_twin (by decide),zero_add]
  rw [norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  have h := norm_add_le (line w i • e₃) (third w i • ((2:ℂ) • e₃ + twin 5))
  have hh := norm_add_le ((2:ℂ) • e₃) (twin 5)
  rw [norm_smul,Complex.norm_ofNat,e₃_norm,twin_norm (by decide)] at hh
  rw [norm_smul,e₃_norm,norm_smul] at h
  linarith only [h,line_bound hw i,mul_le_mul (third_bound hw i) hh
    (norm_nonneg _) (by norm_num)]

end Arc
end DelayedHopf
