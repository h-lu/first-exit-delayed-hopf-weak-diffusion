module

public import HopfSolutions.Proof.ArcMoments
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Sharp entropy bounds for the two kernels and the elementary time rescaling identities. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


variable {x t y : ℝ} {p : Plane}

lemma ent_nonpos (ht : t ∈ Icc (0:ℝ) 1) : ent t ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos ht.1 (Real.log_nonpos ht.1 ht.2)

lemma ent_mul (x y : ℝ) : ent (x*y) = ent x*y+x*ent y := by
  rcases eq_or_ne x 0 with rfl|hx
  · simp [ent]
  rcases eq_or_ne y 0 with rfl|hy
  · simp [ent]
  rw [ent,Real.log_mul hx hy,ent,ent]
  ring

lemma split3 (p : Plane) (x : ℝ) :
    ent (p.1*x)+ent (p.2*x)+ent (part p*x) = ent x+ent3 p*x := by
  rw [ent_mul,ent_mul,ent_mul,ent3]
  unfold part
  ring

lemma split2 (t x : ℝ) : ent (t*x)+ent ((1-t)*x) = ent x+ent2 t*x := by
  rw [ent_mul,ent_mul,ent2]
  ring

lemma ent3_size (hp : p ∈ triangle) : |ent3 p| ≤ 1.1 := by
  obtain ⟨h₁,h₂,h₃⟩ := coords hp
  rw [ent3,abs_of_nonpos (add_nonpos (add_nonpos (ent_nonpos h₁) (ent_nonpos h₂)) (ent_nonpos h₃))]
  have hh (u : ℝ) (hu : 0 ≤ u) : 3*u-1 ≤ 3*Real.log 3*u+3*ent u := by
    have hv : 3*u-1 ≤ ent (3*u) := Real.self_sub_one_le_mul_log (by positivity)
    rwa [ent_mul,show ent 3 = 3*Real.log 3 by rfl] at hv
  have h₄ : Real.log 3*(p.1+p.2+part p) = Real.log 3 := by unfold part; ring
  have h₅ : p.1+p.2+part p = 1 := by unfold part; ring
  linarith only [hh _ h₁.1,hh _ h₂.1,hh _ h₃.1,h₄,h₅,Real.log_three_lt_d9]

lemma ent2_size (ht : t ∈ Icc (0:ℝ) 1) : |ent2 t| ≤ 0.694 := by
  have hu : 1-t ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  rw [ent2,abs_of_nonpos (add_nonpos (ent_nonpos ht) (ent_nonpos hu))]
  have hh (u : ℝ) (h : 0 ≤ u) : 2*u-1 ≤ 2*Real.log 2*u+2*ent u := by
    have hv : 2*u-1 ≤ ent (2*u) := Real.self_sub_one_le_mul_log (by positivity)
    rwa [ent_mul,show ent 2 = 2*Real.log 2 by rfl] at hv
  linarith only [hh _ ht.1,hh _ hu.1,Real.log_two_lt_d9]

lemma arc_turn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    (∫ t, f t ∂arcMeasure) = ∫ x, f (turn 1 x) ∂unit := by
  have hf := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (a := 0) (b := 1)
    (g := fun t => edge 1 t • f t) (f := turn 1) (f' := speed 1)
    (by unfold turn; fun_prop) (fun _ _ => turn_deriv ..)
    (fun x hx => (speed_pos zero_lt_one (by simpa using hx)).le)
  rw [show turn 1 0 = 0 by simp [turn],show turn 1 1 = 1 by simp [turn]] at hf
  rw [arcsine,← hf,integral_unit]
  apply integral_congr_ae
  filter_upwards [unit_mem] with x hx
  rw [Function.comp_apply,smul_smul,edge_speed zero_lt_one hx,one_smul]

lemma arc_cross : (∫ t, t*(1-t) ∂arcMeasure) = 1/8 := by
  have hu (x : ℝ) : turn 1 x*(1-turn 1 x) = Real.sin (π*x)^2/4 := by
    calc
      _ = Real.sin (π/2*x)^2 * Real.cos (π/2*x)^2 := by
        rw [turn,one_mul,← Real.cos_sq']
      _ = _ := by
        rw [show π*x = 2*(π/2*x) by ring,Real.sin_two_mul]
        ring
  rw [arc_turn,← integral_unit]
  simp_rw [hu]
  rw [intervalIntegral.integral_div]
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun x => Real.sin x ^ 2) Real.pi_ne_zero
  simp only [h,integral_sin_sq,mul_zero,mul_one,Real.sin_zero,Real.sin_pi,zero_mul,sub_zero,zero_add]
  rw [smul_eq_mul]
  field_simp [Real.pi_ne_zero]
  ring


lemma arc_squares : (∫ t, t^2+(1-t)^2 ∂arcMeasure) = 3/4 := by
  have hh := arc_int (g := fun t => t*(1-t)) (by fun_prop)
  have he : (fun t : ℝ => t^2+(1-t)^2) = fun t => 1-2*(t*(1-t)) := by ext; ring
  rw [he,integral_sub (integrable_const _) (hh.const_mul _),integral_const_mul,arc_cross]
  norm_num

lemma arc_half : (∫ t, t ∂arcMeasure) = 1/2 := by
  rw [arc_turn,← integral_unit]
  simp only [turn,one_mul]
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun x => Real.sin x ^ 2) (half_pos Real.pi_pos).ne'
  rw [h,mul_zero,mul_one,integral_sin_sq,Real.sin_zero,Real.cos_pi_div_two,smul_eq_mul]
  field_simp [Real.pi_ne_zero]
  ring

end Arc
end DelayedHopf
