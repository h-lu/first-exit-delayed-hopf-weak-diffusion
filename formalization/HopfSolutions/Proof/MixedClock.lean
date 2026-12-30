module

public import HopfSolutions.Proof.BranchRange
public import HopfSolutions.Proof.Blowup

/-! Hyperbolic substitution in the defining real integral for the singular time. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Hyperbolic

def J (P Q : ℝ) := Real.sqrt (P*Q)
def scale (P Q : ℝ) := J P Q ^ 2 / (P-Q)^3
def start (P Q : ℝ) := Real.log (P / J P Q)
def change (P Q x : ℝ) := (2 * J P Q * Real.sinh x / (P-Q))^2
def speed (P Q x : ℝ) := 8 * J P Q ^ 2 * Real.sinh x * Real.cosh x / (P-Q)^2

variable {P Q : ℝ}

lemma J_pos (hq : 0 < Q) (h : Q < P) : 0 < J P Q :=
  Real.sqrt_pos.mpr (mul_pos (hq.trans h) hq)

lemma J_sq (hq : 0 < Q) (h : Q < P) : J P Q ^ 2 = P*Q :=
  Real.sq_sqrt (mul_pos (hq.trans h) hq).le

lemma scale_pos (hq : 0 < Q) (h : Q < P) : 0 < scale P Q :=
  div_pos (pow_pos (J_pos hq h) _) (pow_pos (sub_pos.mpr h) _)

lemma start_pos (hq : 0 < Q) (h : Q < P) : 0 < start P Q := by
  have hp := hq.trans h
  apply Real.log_pos
  rw [lt_div_iff₀ (J_pos hq h),one_mul]
  nlinarith [J_sq hq h,mul_lt_mul_of_pos_left h hp]

lemma start_exp (hq : 0 < Q) (h : Q < P) :
    Real.exp (start P Q) = P / J P Q :=
  Real.exp_log (div_pos (hq.trans h) (J_pos hq h))

lemma start_neg (hq : 0 < Q) (h : Q < P) :
    Real.exp (-start P Q) = Q / J P Q := by
  rw [Real.exp_neg,start_exp hq h,inv_div]
  exact (div_eq_div_iff (hq.trans h).ne' (J_pos hq h).ne').mpr
    (by nlinarith [J_sq hq h])

lemma start_sinh (hq : 0 < Q) (h : Q < P) :
    Real.sinh (start P Q) = (P-Q) / (2 * J P Q) := by
  rw [Real.sinh_eq,start_exp hq h,start_neg hq h]
  ring

lemma change_start (hq : 0 < Q) (h : Q < P) : change P Q (start P Q) = 1 := by
  have hd := sub_pos.mpr h
  have hj := J_pos hq h
  rw [change,start_sinh hq h]
  field_simp

lemma change_deriv (P Q x : ℝ) : HasDerivAt (change P Q) (speed P Q x) x := by
  convert (((Real.hasDerivAt_sinh x).const_mul (2 * J P Q)).div_const (P-Q)).pow 2 using 1
  · rfl
  unfold speed
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

lemma rad_change (hq : 0 < Q) (h : Q < P) (x : ℝ) :
    Clock.rad P Q (change P Q x) = (2 * J P Q * Real.cosh x)^2 := by
  have hd := sub_pos.mpr h
  rw [Clock.rad, change, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hd.ne')]
  simp only [mul_pow,Real.cosh_sq]
  nlinarith [J_sq hq h]

lemma integrand (hq : 0 < Q) (h : Q < P) {x : ℝ} (hx : 0 ≤ x) :
    Clock.kernel P Q (change P Q x) * speed P Q x =
      8 * scale P Q * (Real.sinh x)^2 := by
  have hd := sub_pos.mpr h
  have hj := J_pos hq h
  have hc := Real.cosh_pos x
  have hs := Real.sinh_nonneg_iff.mpr hx
  rw [Clock.kernel,rad_change hq h,change,Real.sqrt_sq (by positivity),
    Real.sqrt_sq (by positivity),speed,scale]
  field_simp

lemma primitive (P Q x : ℝ) :
    HasDerivAt (fun t => 2 * scale P Q * (Real.sinh (2*t) - 2*t))
      (8 * scale P Q * Real.sinh x ^ 2) x := by
  have d := (hasDerivAt_id' x).const_mul (2:ℝ)
  convert ((d.sinh.sub d).const_mul (2 * scale P Q)) using 1
  rw [Real.cosh_two_mul,Real.cosh_sq]
  ring

lemma mixed_clock (hq : 0 < Q) (h : Q < P) :
    blowup P Q = scale P Q * (Real.sinh (2 * start P Q) - 2 * start P Q) := by
  have hc : ContinuousOn (Clock.kernel P Q) (change P Q '' uIcc 0 (start P Q)) := by
    have cr : Continuous (Clock.rad P Q) := by unfold Clock.rad; fun_prop
    apply Real.continuous_sqrt.continuousOn.div cr.sqrt.continuousOn
    rintro _ ⟨x,_,rfl⟩
    rw [rad_change hq h]
    have hj := J_pos hq h
    have hcx := Real.cosh_pos x
    positivity
  have ht := intervalIntegral.integral_comp_mul_deriv'
    (f' := speed P Q) (fun x _ => change_deriv P Q x)
    (by apply Continuous.continuousOn; unfold speed; fun_prop) hc
  rw [change_start hq h,show change P Q 0 = 0 by simp [change]] at ht
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := start P Q)
    (f' := fun x => 8 * scale P Q * Real.sinh x ^ 2) (fun x _ => primitive P Q x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hc' : (∫ x in (0:ℝ)..start P Q, (Clock.kernel P Q ∘ change P Q) x * speed P Q x) =
      ∫ x in (0:ℝ)..start P Q, 8 * scale P Q * Real.sinh x ^ 2 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (start_pos hq h).le]
    exact fun x hx => integrand hq h hx.1
  change (∫ x in (0:ℝ)..1, Clock.kernel P Q x)/2 = _
  rw [← ht,hc',he]
  simp only [mul_zero,Real.sinh_zero,sub_zero]
  ring

end Hyperbolic
end DelayedHopf
