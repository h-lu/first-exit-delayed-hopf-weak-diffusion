module

public import HopfSolutions.Proof.LapGamma

/-! The exact leading root and the constant unit kernel. -/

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

lemma power_mul (hr : 0 < r) (hz : z ≠ 0) (w : ℂ) :
    ((r:ℂ)*z)^w = (r:ℂ)^w * z^w := by
  have hn := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hn hz),Complex.log_ofReal_mul hr hz,
    add_mul,Complex.exp_add,Complex.cpow_def_of_ne_zero hz,Complex.cpow_def_of_ne_zero hn,
    Complex.ofReal_log hr.le]

lemma unit_pair (hk : 0 ≤ k) : Pair k (kernel 1) (fun z => z⁻¹) := by
  apply (gamma_pair one_pos hk).congr
  intro z hz
  simp

def rootK (x : ℝ) := Real.sqrt (6*π*x)
def basis (x : ℝ) := ((Real.sqrt (6*π):ℂ)⁻¹) • kernel (1/2) x

lemma rootK_pos (hx : 0 < x) : 0 < rootK x := by unfold rootK; positivity

lemma basis_exact (hx : 0 < x) : basis x = (rootK x:ℂ)⁻¹ := by
  rw [basis,kernel_pos _ hx,rootK,Real.sqrt_mul (by positivity : 0 ≤ 6*π),smul_eq_mul,
    show (1/2:ℝ)-1 = -(1/2) by norm_num,Real.rpow_neg hx.le,← Real.sqrt_eq_rpow,
    Complex.ofReal_mul,Complex.ofReal_inv,mul_inv_rev,mul_comm]

lemma root_form (hz : z ≠ 0) : (6*z)^(1/2:ℂ) =
    (Real.sqrt 6:ℂ) * z^((1/2:ℝ):ℂ) := by
  rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow (by norm_num : (0:ℝ) ≤ 6),
    ← power_mul (by norm_num : (0:ℝ) < 6) hz]
  norm_num

lemma basis_pair (hk : 0 ≤ k) : Pair k (fun x => basis x • Arc.e) baseOdd := by
  have hv := ((gamma_pair (by norm_num : (0:ℝ)<1/2) hk).smul
    ((Real.sqrt (6*π):ℂ)⁻¹)).map (ContinuousLinearMap.toSpanSingleton ℂ Arc.e)
  apply hv.congr
  intro z hz
  rw [ContinuousLinearMap.toSpanSingleton_apply,baseOdd,root_form (right_ne (hk.trans_lt hz)),
    Complex.Gamma_ofReal,Real.Gamma_one_half_eq,smul_eq_mul,Real.sqrt_mul
      (by norm_num : (0:ℝ) ≤ 6),Complex.ofReal_mul]
  have hp : (Real.sqrt π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  congr 1
  field_simp

end Bromwich
end DelayedHopf
