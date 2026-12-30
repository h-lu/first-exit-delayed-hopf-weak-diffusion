module

public import HopfSolutions.Proof.ArcKernelParam

/-! The two integrable weights at the singular endpoint and their exact cell integrals. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace EvenFlow

open Arc


variable {x y a b : ℝ}

def rho (x : ℝ) := (1-x)^(1/3:ℝ)
def fWeight (x : ℝ) := (1-x)^(-(1/3):ℝ)
def gWeight (x : ℝ) := (1-x)^(-(2/3):ℝ)
def logWeight (x : ℝ) := |Real.log (1-x)|

lemma rho_cont : Continuous rho :=
  (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/3)).comp (continuous_const.sub continuous_id)
lemma rho_zero : rho 0 = 1 := by simp [rho]
lemma rho_one : rho 1 = 0 := by norm_num [rho,Real.zero_rpow]
lemma rho_pos (h : x < 1) : 0 < rho x := Real.rpow_pos_of_pos (sub_pos.mpr h) _
lemma rho_nn (h : x ≤ 1) : 0 ≤ rho x := Real.rpow_nonneg (sub_nonneg.mpr h) _
lemma rho_anti (h : x ≤ y) (hy : y ≤ 1) : rho y ≤ rho x :=
  Real.rpow_le_rpow (sub_nonneg.mpr hy) (sub_le_sub_left h 1) (by norm_num)
lemma rho_le (hx : x ∈ Icc (0:ℝ) 1) : rho x ≤ 1 := (rho_anti hx.1 hx.2).trans_eq rho_zero

lemma rho_sq (h : x ≤ 1) : rho x^2 = (1-x)^(2/3:ℝ) := by
  rw [rho,← Real.rpow_mul_natCast (sub_nonneg.mpr h)]
  norm_num
lemma rho_cube (h : x ≤ 1) : rho x^3 = 1-x := by
  rw [rho,← Real.rpow_mul_natCast (sub_nonneg.mpr h)]
  norm_num

lemma fWeight_eq (h : x ≤ 1) : fWeight x = (rho x)⁻¹ := Real.rpow_neg (sub_nonneg.mpr h) _
lemma gWeight_eq (h : x ≤ 1) : gWeight x = (rho x^2)⁻¹ := by
  rw [rho_sq h]; exact Real.rpow_neg (sub_nonneg.mpr h) _
lemma fWeight_nn (h : x ≤ 1) : 0 ≤ fWeight x := Real.rpow_nonneg (sub_nonneg.mpr h) _
lemma gWeight_nn (h : x ≤ 1) : 0 ≤ gWeight x := Real.rpow_nonneg (sub_nonneg.mpr h) _
lemma logWeight_nn (x : ℝ) : 0 ≤ logWeight x := abs_nonneg _

lemma fWeight_le (h : x ≤ y) (hy : y < 1) : fWeight x ≤ fWeight y := by
  rw [fWeight_eq (h.trans hy.le),fWeight_eq hy.le]
  exact inv_anti₀ (rho_pos hy) (rho_anti h hy.le)

lemma one_fWeight (hx : x ∈ Ico (0:ℝ) 1) : 1 ≤ fWeight x := by
  simpa [fWeight] using fWeight_le hx.1 hx.2

lemma fWeight_gWeight (hx : x ∈ Icc (0:ℝ) 1) : fWeight x ≤ gWeight x := by
  rw [fWeight_eq hx.2,gWeight_eq hx.2]
  rcases eq_or_lt_of_le hx.2 with rfl|h
  · simp [rho_one]
  exact (inv_anti₀ (pow_pos (rho_pos h) _) (by
    rw [sq]; exact mul_le_of_le_one_right (rho_pos h).le (rho_le hx)))

lemma fWeight_cont (hx : x < 1) : ContinuousAt fWeight x := by
  have h := sub_pos.mpr hx
  unfold fWeight; fun_prop (disch := exact Or.inl h.ne')
lemma gWeight_cont (hx : x < 1) : ContinuousAt gWeight x := by
  have h := sub_pos.mpr hx
  unfold gWeight; fun_prop (disch := exact Or.inl h.ne')
lemma logWeight_cont (hx : x < 1) : ContinuousAt logWeight x := by
  unfold logWeight; fun_prop (disch := exact (sub_pos.mpr hx).ne')

lemma fWeight_integral (ha : a ≤ 1) (hb : b ≤ 1) :
    (∫ x in a..b, fWeight x) = 3/2*(rho a^2-rho b^2) := by
  rw [rho_sq ha,rho_sq hb]
  unfold fWeight
  rw [intervalIntegral.integral_comp_sub_left (fun t => t^(-(1/3):ℝ)),
    integral_rpow (Or.inl (by norm_num)),show -(1/3:ℝ)+1=2/3 by norm_num]
  ring

lemma gWeight_integral (a b : ℝ) :
    (∫ x in a..b, gWeight x) = 3*(rho a-rho b) := by
  unfold gWeight rho
  rw [intervalIntegral.integral_comp_sub_left (fun t => t^(-(2/3):ℝ)),
    integral_rpow (Or.inl (by norm_num)),show -(2/3:ℝ)+1=1/3 by norm_num]
  ring

lemma fWeight_int : Integrable fWeight unit := by
  by_contra h
  have hi : (∫ x, fWeight x ∂unit) = 0 := integral_undef h
  rw [← integral_unit,fWeight_integral zero_le_one le_rfl,rho_one,rho_zero] at hi
  norm_num at hi

lemma gWeight_int : Integrable gWeight unit := by
  by_contra h
  have hi : (∫ x, gWeight x ∂unit) = 0 := integral_undef h
  rw [← integral_unit,gWeight_integral,rho_one,rho_zero] at hi
  norm_num at hi

end EvenFlow
end DelayedHopf
