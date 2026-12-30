module

public import HopfSolutions.Proof.EnergySize
public import Mathlib.Analysis.Real.Pi.Bounds

/-! Two exponential weights on a single period. The boundary terms cancel in their sum. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace DampingEnergy

open Heat


abbrev period : ℝ := 2*π
lemma period_pos : 0 < period := by unfold period; positivity

def left (δ t : ℝ) := Real.exp (-δ⁻¹*t)
def right (δ t : ℝ) := Real.exp (δ⁻¹*(t-period))
def weight (δ t : ℝ) := left δ t + right δ t
def bias (δ t : ℝ) := (right δ t - left δ t) / weight δ t

lemma left_pos (δ t : ℝ) : 0 < left δ t := Real.exp_pos _
lemma right_pos (δ t : ℝ) : 0 < right δ t := Real.exp_pos _
lemma weight_pos (δ t : ℝ) : 0 < weight δ t := add_pos (left_pos _ _) (right_pos _ _)

lemma bias_le (δ t : ℝ) : |bias δ t| ≤ 1 := by
  rw [bias,abs_div,abs_of_pos (weight_pos _ _),div_le_one (weight_pos _ _),weight,abs_le]
  constructor <;> linarith [left_pos δ t,right_pos δ t]

lemma left_der (δ t : ℝ) : HasDerivAt (left δ) (left δ t * (-δ⁻¹)) t := by
  unfold left
  simpa using (((hasDerivAt_id' t).const_mul (-δ⁻¹)).exp)

lemma right_der (δ t : ℝ) : HasDerivAt (right δ) (right δ t * δ⁻¹) t := by
  unfold right
  simpa using ((((hasDerivAt_id' t).sub_const period).const_mul δ⁻¹).exp)

lemma weight_der (δ t : ℝ) :
    HasDerivAt (weight δ) (δ⁻¹ * (weight δ t * bias δ t)) t := by
  have hh : weight δ t * bias δ t = right δ t - left δ t :=
    mul_div_cancel₀ _ (weight_pos _ _).ne'
  rw [hh]
  convert (left_der δ t).add (right_der δ t) using 1
  · rfl
  ring

@[fun_prop] lemma left_cont (δ : ℝ) : Continuous (left δ) := by unfold left; fun_prop
@[fun_prop] lemma right_cont (δ : ℝ) : Continuous (right δ) := by unfold right; fun_prop
@[fun_prop] lemma weight_cont (δ : ℝ) : Continuous (weight δ) := (left_cont _).add (right_cont _)
@[fun_prop] lemma bias_cont (δ : ℝ) : Continuous (bias δ) :=
  ((right_cont _).sub (left_cont _)).div (weight_cont _) (fun x => (weight_pos δ x).ne')

@[simp] lemma left_zero (δ : ℝ) : left δ 0 = 1 := by simp [left]
@[simp] lemma right_period (δ : ℝ) : right δ period = 1 := by simp [right]
lemma right_zero (δ : ℝ) : right δ 0 = left δ period := by simp [right,left]
lemma weight_period (δ : ℝ) : weight δ period = weight δ 0 := by
  rw [weight,weight,right_period,left_zero,right_zero,add_comm]

variable {δ : ℝ}

lemma total (hd : 0 < δ) : (∫ t in (0:ℝ)..period, weight δ t) ≤ 2*δ := by
  have hg : ∀ t, HasDerivAt (fun r => δ*(right δ r - left δ r)) (weight δ t) t := by
    intro t
    convert ((right_der δ t).sub (left_der δ t)).const_mul δ using 1
    unfold weight
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg t)
    ((weight_cont _).intervalIntegrable _ _),right_period,left_zero,right_zero]
  nlinarith [mul_pos hd (left_pos δ period)]

lemma trace_margin (hd : 0 < δ) (he : δ ≤ 1) : 1/2 ≤ 1-left δ period := by
  have hp : 1 ≤ δ⁻¹ * period :=
    one_le_mul_of_one_le_of_one_le (one_le_inv₀ hd |>.mpr he)
      (by unfold period; linarith [Real.pi_gt_three])
  have hh : 2 ≤ Real.exp (δ⁻¹*period) := by linarith [Real.add_one_le_exp (δ⁻¹*period)]
  rw [left,neg_mul,Real.exp_neg,← one_div]
  linarith [one_div_le_one_div_of_le zero_lt_two hh]

end DampingEnergy
end DelayedHopf
