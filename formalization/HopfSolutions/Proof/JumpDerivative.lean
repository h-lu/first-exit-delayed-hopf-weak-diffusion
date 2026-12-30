module

public import HopfSolutions.Proof.JumpBoundary

/-! Differentiating the boundary expression on the ray with positive real part. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Jump

open Bromwich Emission EvenIntegral

variable {a : Data} {b : Setup} {Y : Inner} {γ x y t v u r B C M : ℝ} {z c w h k : ℂ}

lemma ray_power (hc : c ≠ 0) (ht : 0 < t) :
    c^(5/3:ℂ)*diffKernel (c*t) = (↑(t^(-5/3:ℝ)):ℂ)*(1-Complex.exp (-(c*t))) := by
  have hn := Complex.cpow_ne_zero_iff.mpr (Or.inl hc : c ≠ 0 ∨ (5/3:ℂ) = 0)
  have hh : (c*(t:ℂ))^(5/3:ℂ) = (↑(t^(5/3:ℝ)):ℂ) * c^(5/3:ℂ) := by
    rw [mul_comm c, power_mul ht hc,Complex.ofReal_cpow ht.le]
    norm_num
  rw [diffKernel,hh,neg_div,Real.rpow_neg ht.le,Complex.ofReal_inv]
  have hp := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht (5/3:ℝ)).ne'
  field_simp

lemma boundary_deriv (hc : c ≠ 0) (ht : 0 < t) :
    HasDerivAt (boundary c)
      ((-2/3*c^(5/3:ℂ))*diffKernel (c*t) + c*damped c (Bromwich.kernel (1/3)) t) t := by
  have hu := (Real.hasDerivAt_rpow_const (p := -2/3) (Or.inl ht.ne')).ofReal_comp
  have hv := (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c).neg.cexp).const_sub 1
  convert hu.mul hv using 1
  · rfl
  rw [mul_assoc (-2/3:ℂ),ray_power hc ht,damped,kernel_pos _ ht,smul_eq_mul,
    show (-2/3-1:ℝ) = -5/3 by norm_num,show (1/3-1:ℝ) = -2/3 by norm_num]
  simp only [Pi.neg_apply,Complex.ofRealCLM_apply,Complex.ofReal_one,Complex.ofReal_mul,
    Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_ofNat]
  ring

lemma gamma_integral (hc : 0 < c.re) :
    (∫ t in Ioi (0:ℝ), damped c (Bromwich.kernel (1/3)) t) =
      (c^(1/3:ℂ))⁻¹ * Complex.Gamma (1/3) := by
  have hi := (gamma_pair (by norm_num : (0:ℝ) < 1/3) le_rfl).eq hc
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun t ht => by rw [damped,kernel_neg _ (not_lt.mp ht),smul_zero])]
  simpa only [transform,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using hi


lemma ray_integral (hc : 0 < c.re) (hh : 1 ≤ ‖c‖) :
    (∫ t in Ioi (0:ℝ), diffKernel (c*t)) = 3/2*Complex.Gamma (1/3)/c := by
  have hn := right_ne hc
  have ha := (ray_int hc hh).const_mul ((-2/3:ℂ)*c^(5/3:ℂ))
  have hb := (((kernel_basic (by norm_num : (0:ℝ) < 1/3)).damped_int hc).integrableOn
    (s := Ioi 0)).const_mul c
  have he := integral_Ioi_of_hasDerivAt_of_tendsto (boundary_cont hc.le)
    (fun _ ht => boundary_deriv hn ht) (ha.add hb) (boundary_limit hc.le)
  rw [boundary_zero,sub_self,integral_add ha hb,integral_const_mul,integral_const_mul,
    gamma_integral hc] at he
  have hp : c^(5/3:ℂ) * c^(1/3:ℂ) = c^2 := by
    rw [← Complex.cpow_add _ _ hn,show (5/3+1/3:ℂ) = (2:ℕ) by norm_num,Complex.cpow_natCast]
  have hk := Complex.cpow_ne_zero_iff.mpr (Or.inl hn : c ≠ 0 ∨ (1/3:ℂ) = 0)
  have hu := congrArg (fun a => a * c^(1/3:ℂ)) he
  rw [add_mul,mul_assoc c, mul_comm ((c^(1/3:ℂ))⁻¹),mul_assoc (Complex.Gamma _),
    inv_mul_cancel₀ hk,mul_one,zero_mul,mul_right_comm (_ * c^(5/3:ℂ)),
    mul_assoc (-2/3:ℂ),hp] at hu
  apply mul_left_cancel₀ hn
  field_simp
  apply mul_left_cancel₀ hn
  linear_combination -3 * hu

end Jump
end DelayedHopf
