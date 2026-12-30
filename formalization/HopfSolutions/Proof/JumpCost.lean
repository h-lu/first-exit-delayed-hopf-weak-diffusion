module

public import HopfSolutions.Proof.EvenIntResponse

/-! Integrable majorants for the fractional increment kernel on both sides of a vertical line. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Jump

open Bromwich Emission EvenIntegral

variable {a : Data} {b : Setup} {Y : Inner} {γ x y t v u r B C M : ℝ} {z c w h k : ℂ}

def cost (v : ℝ) := if v ≤ 1 then 2*v^(-2/3:ℝ) else 2*v^(-5/3:ℝ)
def envelope (v : ℝ) := cost |v|

lemma cost_int : IntegrableOn cost (Ioi (0:ℝ)) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one (α := ℝ)),integrableOn_union]
  constructor
  · have ht : IntervalIntegrable (fun v : ℝ => v^(-2/3:ℝ)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    apply (ht.1.const_mul 2).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    simp [cost,hv.2]
  apply ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-5/3:ℝ) < -1) one_pos).const_mul 2).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  simp [cost,not_le.mpr hv]

lemma nonzero : ∀ᵐ v : ℝ, v ≠ 0 := by simp [ae_iff]

lemma envelope_int : Integrable envelope := by
  have hi := (integrable_indicator_iff measurableSet_Ioi).mpr cost_int
  apply (hi.add hi.comp_neg).congr
  filter_upwards [nonzero] with v hv
  rcases lt_or_gt_of_ne hv with ht|ht
  · simp [envelope,abs_of_neg ht,ht,ht.not_gt]
  simp [envelope,abs_of_pos ht,ht,ht.not_gt]

def diffKernel (z : ℂ) := (1-Complex.exp (-z)) / z^(5/3:ℂ)

lemma diff_cont (hz : z ∈ Complex.slitPlane) : ContinuousAt diffKernel z := by
  have hc := (differentiableAt_id (𝕜 := ℂ) (x := z)).cpow_const (c := (5/3:ℂ)) hz
  exact (continuousAt_const.sub (continuousAt_id.neg.cexp)).div hc.continuousAt
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero hz)))

lemma exp_bound (hz : 0 ≤ z.re) :
    ‖1-Complex.exp (-z)‖ ≤ 2 ∧ ‖1-Complex.exp (-z)‖ ≤ 2*‖z‖ := by
  have h : ‖1-Complex.exp (-z)‖ ≤ 2 := by
    refine (norm_sub_le ..).trans ?_
    rw [norm_one,Complex.norm_exp,Complex.neg_re]
    linarith only [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz)]
  refine ⟨h,?_⟩
  rcases le_total ‖z‖ 1 with ht|ht
  · rw [norm_sub_rev,← norm_neg z]
    exact Complex.norm_exp_sub_one_le (by simpa)
  linarith

lemma diff_bound (hz : 0 ≤ z.re) (hv : 0 < v) (ht : v ≤ ‖z‖) :
    ‖diffKernel z‖ ≤ cost v := by
  have hp := hv.trans_le ht
  rw [diffKernel,norm_div,show (5/3:ℂ) = ((5/3:ℝ):ℂ) by norm_num,Complex.norm_cpow_real,cost]
  split
  · apply le_trans (div_le_div_of_nonneg_right (exp_bound hz).2 (Real.rpow_nonneg hp.le _))
    rw [show (5/3:ℝ) = 2/3+1 by norm_num,Real.rpow_add_one hp.ne',
      mul_div_mul_right _ _ hp.ne',div_eq_mul_inv,← Real.rpow_neg hp.le,neg_div]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hv ht (by norm_num)) (by norm_num)
  apply le_trans (div_le_div_of_nonneg_right (exp_bound hz).1 (Real.rpow_nonneg hp.le _))
  rw [div_eq_mul_inv,← Real.rpow_neg hp.le,neg_div]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hv ht (by norm_num)) (by norm_num)

end Jump
end DelayedHopf
