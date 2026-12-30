module

public import HopfSolutions.Proof.ArcModes
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The arcsine and square-root weights as normalized one-dimensional integrals. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


open intervalIntegral
variable {a : ℝ}

def unit : Measure ℝ := volume.restrict (Ioo 0 1)

lemma unit_mem : ∀ᵐ t ∂unit, t ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo

instance unit_probability : IsProbabilityMeasure unit := by
  constructor
  simp [unit,Real.volume_Ioo]

lemma integral_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    (∫ t in (0:ℝ)..1, f t) = ∫ t, f t ∂unit := by
  rw [integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]; rfl

def edge (a x : ℝ) := (π*Real.sqrt (x*(a-x)))⁻¹
def root (x : ℝ) := (2*Real.sqrt x)⁻¹

lemma edge_nn (a x : ℝ) : 0 ≤ edge a x := by unfold edge; positivity
lemma root_nn (x : ℝ) : 0 ≤ root x := by unfold root; positivity

def turn (a x : ℝ) := a * (Real.sin (π/2*x))^2
def speed (a x : ℝ) := a * π * Real.sin (π/2*x) * Real.cos (π/2*x)

lemma turn_deriv (a x : ℝ) : HasDerivAt (turn a) (speed a x) x := by
  convert ((((hasDerivAt_id' x).const_mul (π/2)).sin.pow 2).const_mul a) using 1
  · rfl
  unfold speed
  norm_num
  ring

lemma speed_pos (ha : 0 < a) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : 0 < speed a x := by
  have hm := mul_pos (half_pos Real.pi_pos) hx.1
  have hh := mul_lt_of_lt_one_right (half_pos Real.pi_pos) hx.2
  have hs := Real.sin_pos_of_pos_of_lt_pi hm (hh.trans (half_lt_self Real.pi_pos))
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hh⟩
  unfold speed
  positivity

lemma edge_speed (ha : 0 < a) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    speed a x * edge a (turn a x) = 1 := by
  have h := speed_pos ha hx
  have hp := Real.pi_pos
  have hh : turn a x*(a-turn a x) = (speed a x/π)^2 := by
    unfold turn speed
    rw [show a-a*Real.sin (π/2*x)^2 = a*Real.cos (π/2*x)^2 by
      linarith [congrArg (fun y : ℝ => a*y) (Real.sin_sq_add_cos_sq (π/2*x))]]
    field_simp
  rw [edge,hh,Real.sqrt_sq (by positivity)]
  field_simp

lemma edge_integral (ha : 0 < a) :
    (∫ x in (0:ℝ)..a, edge a x) = 1 := by
  have hf := integral_deriv_smul_comp_of_deriv_nonneg (a := 0) (b := 1) (g := edge a)
    (f := turn a) (f' := speed a) (by unfold turn; fun_prop)
    (fun x _ => turn_deriv a x) (fun x hx => (speed_pos ha (by simpa using hx)).le)
  rw [show turn a 0 = 0 by simp [turn],show turn a 1 = a by simp [turn]] at hf
  rw [← hf,integral_unit]
  calc
    _ = ∫ _x, (1:ℝ) ∂unit :=
      integral_congr_ae (unit_mem.mono (fun _ hx => edge_speed ha hx))
    _ = 1 := by simp

lemma edge_int (ha : 0 < a) : IntervalIntegrable (edge a) volume 0 a := by
  by_contra h
  exact zero_ne_one ((integral_undef h).symm.trans (edge_integral ha))

lemma square_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    (∫ x, root x • f x ∂unit) = ∫ t, f (t^2) ∂unit := by
  have hf := integral_deriv_smul_comp_of_deriv_nonneg (a := 0) (b := 1)
    (g := fun x => root x • f x) (f := fun t => t^2) (f' := fun t => 2*t)
    (by fun_prop) (fun x _ => by simpa using! (hasDerivAt_id' x).pow 2)
    (fun x hx => by have : x ∈ Ioo (0:ℝ) 1 := by simpa using hx
                    exact (mul_pos zero_lt_two this.1).le)
  rw [zero_pow (by decide),one_pow,integral_unit,integral_unit] at hf
  rw [← hf]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [unit_mem] with x hx
  simp only [Function.comp_apply,root,smul_smul,Real.sqrt_sq hx.1.le]
  rw [mul_inv_cancel₀ (mul_pos zero_lt_two hx.1).ne',one_smul]

lemma root_integral : (∫ x, root x ∂unit) = 1 := by
  simpa using square_integral (fun _ => (1:ℝ))

lemma root_int : Integrable root unit := by
  by_contra h
  exact zero_ne_one ((integral_undef h).symm.trans root_integral)

end Arc
end DelayedHopf
