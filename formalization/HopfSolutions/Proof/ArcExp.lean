module

public import HopfSolutions.Proof.ArcRate

/-! Uniform estimates on the exponential factors after removal of the logarithmic part. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


variable {a w : ℂ} {r B L : ℝ}
abbrev Small (r : ℝ) := r ∈ Ico (0:ℝ) 1.0001

lemma Small.sub {t : ℝ} (hr : Small r) (ht : t ∈ Icc (0:ℝ) 1) : Small (t*r) :=
  ⟨mul_nonneg ht.1 hr.1,(mul_le_of_le_one_left hr.1 ht.2).trans_lt hr.2⟩

lemma Small.in_disk (hr : Small r) {z : ℂ} (hz : ‖z‖ ≤ r) : z ∈ disk :=
  hz.trans_lt hr.2

lemma rate_lip {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℂ → E}
    (hd : ∀ z, HasDerivAt f (g z) z) (hc : ∀ z, ‖z‖ ≤ r → ‖g z‖ ≤ B)
    {z v : ℂ} (hz : ‖z‖ ≤ r) (hv : ‖v‖ ≤ r) :
    ‖f z-f v‖ ≤ B*‖z-v‖ := by
  apply (convex_closedBall (0:ℂ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hd z).hasDerivWithinAt) (fun z h => hc z (by simpa using h))
  · simpa
  simpa

def factor (a z : ℂ) := Complex.exp (a*z)
def drift (a z : ℂ) := factor a z-1
def second (a z : ℂ) := drift a z-a*z

lemma factor_deriv (a z : ℂ) : HasDerivAt (factor a) (factor a z*a) z := by
  simpa only [mul_one] using! ((hasDerivAt_id' z).const_mul a).cexp

lemma rate_factor (hr : Small r) (ha : ‖a‖ ≤ L) (hB : Real.exp (L*1.0001) ≤ B) :
    Rate r (factor a) B (B*L) := by
  have h₁ (z : ℂ) (hz : ‖z‖ ≤ r) : ‖factor a z‖ ≤ B := by
    apply (Complex.norm_exp_le_exp_norm _).trans
    apply le_trans _ hB
    rw [Real.exp_le_exp,norm_mul]
    exact mul_le_mul ha (hz.trans hr.2.le) (norm_nonneg _) ((norm_nonneg _).trans ha)
  refine ⟨h₁,fun _ hz _ hv => rate_lip (factor_deriv a) (fun z ht => ?_) hz hv⟩
  rw [norm_mul]
  exact mul_le_mul (h₁ _ ht) ha (norm_nonneg _) ((Real.exp_pos _).le.trans hB)

lemma rate_drift (hr : Small r) (ha : ‖a‖ ≤ L) (hB : Real.exp (L*1.0001) ≤ B) :
    Rate r (drift a) (B*L*r) (B*L) := by
  have hf := rate_factor hr ha hB
  refine ⟨fun z hz => ?_,fun z hz v hv => by
    rw [drift,drift,sub_sub_sub_cancel_right]; exact hf.diff _ hz _ hv⟩
  have hh := hf.diff _ hz 0 (by simpa using hr.1)
  rw [show factor a 0 = 1 by simp [factor],sub_zero] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hz (mul_nonneg ((Real.exp_pos _).le.trans hB)
    ((norm_nonneg _).trans ha)))

lemma rate_second (hr : Small r) (ha : ‖a‖ ≤ L) (hB : Real.exp (L*1.0001) ≤ B) :
    Rate r (second a) (B*L^2*r^2) (B*L^2*r) := by
  have hd (z) : HasDerivAt (second a) (drift a z*a) z := by
    simpa only [drift,sub_mul,mul_one,one_mul] using!
      (((factor_deriv a z).sub_const 1).sub ((hasDerivAt_id' z).const_mul a))
  have hh (z) (hz : ‖z‖ ≤ r) : ‖drift a z*a‖ ≤ B*L^2*r := by
    rw [norm_mul]
    have ht := (rate_drift hr ha hB).val z hz
    exact (mul_le_mul ht ha (norm_nonneg _) ((norm_nonneg _).trans ht)).trans_eq (by ring)
  refine ⟨fun z hz => ?_,fun _ hz _ hv => rate_lip hd hh hz hv⟩
  have hv := rate_lip hd hh hz (z := z) (v := 0) (by simpa using hr.1)
  rw [show second a 0 = 0 by simp [second,drift,factor],sub_zero,sub_zero] at hv
  exact hv.trans ((mul_le_mul_of_nonneg_left hz
    (mul_nonneg (mul_nonneg ((Real.exp_pos _).le.trans hB) (sq_nonneg _)) hr.1)).trans_eq (by ring))

def a3 (w : ℂ) (p : Plane) := ell w*ent3 p
def a2 (w : ℂ) (t : ℝ) := ell w*ent2 t

lemma a3_bound (hw : w ∈ zone) {p : Plane} (hp : p ∈ triangle) : ‖a3 w p‖ ≤ 0.0163 := by
  rw [a3,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul (ell_bound hw) (ent3_size hp) (abs_nonneg _) (by norm_num)).trans (by norm_num)

lemma a2_bound (hw : w ∈ zone) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ‖a2 w t‖ ≤ 0.0103 := by
  rw [a2,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul (ell_bound hw) (ent2_size ht) (abs_nonneg _) (by norm_num)).trans (by norm_num)

lemma exp3 : Real.exp (0.0163*1.0001) ≤ 1.02 :=
  (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)

lemma exp2 : Real.exp (0.0103*1.0001) ≤ 1.011 :=
  (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)

end Arc
end DelayedHopf
