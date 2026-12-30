module

public import HopfSolutions.Proof.LapContour

/-! Positive support, a vertical bound, and the rate at the origin. -/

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

def recover (k : ℝ) (F : ℂ → E) := inverse F (k+1)

namespace Admissible
variable (hF : Admissible k B F)
include hF

lemma recover_eq (hg : k < γ) (x : ℝ) :
    recover k F x = inverse F γ x := hF.shift (by linarith) hg _

lemma recover_le (hg : k < γ) (x : ℝ) :
    ‖recover k F x‖ ≤ Real.exp (γ*x)/(2*π) * (verticalCost B/γ^(3/8:ℝ)) := by
  have ht := hF.edge.trans hg
  rw [hF.recover_eq hg,inverse_eq,norm_smul,Real.norm_of_nonneg (by positivity :
    0 ≤ Real.exp (γ*x)/(2*π)),← line_integral ht B]
  refine mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le (lineBound_int ht B)
    (Eventually.of_forall (fun v => ?_))) (by positivity)
  rw [rotate_norm]
  exact hF.norm_le hg _

lemma support (hx : x ≤ 0) : recover k F x = 0 := by
  apply norm_le_zero_iff.mp
  have hh : Tendsto (fun γ : ℝ => (1/(2*π))*(verticalCost B/γ^(3/8:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((tendsto_const_nhds (x := verticalCost B)).div_atTop
      (tendsto_rpow_atTop (show (0:ℝ)<3/8 by norm_num))).const_mul (1/(2*π))
  apply ge_of_tendsto hh
  filter_upwards [eventually_gt_atTop k] with γ hg
  have hp := hF.edge.trans hg
  have he := verticalCost_nn hF.bound
  apply (hF.recover_le hg x).trans
  gcongr
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hp.le hx)

lemma origin (hx : 0 < x) (hk : k < x⁻¹) :
    ‖recover k F x‖ ≤ (Real.exp 1/(2*π)*verticalCost B)*x^(3/8:ℝ) := by
  apply (hF.recover_le hk x).trans_eq
  rw [inv_mul_cancel₀ hx.ne',Real.inv_rpow hx.le,div_inv_eq_mul,mul_assoc]

end Admissible

end Bromwich
end DelayedHopf
