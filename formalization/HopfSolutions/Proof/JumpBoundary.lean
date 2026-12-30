module

public import HopfSolutions.Proof.JumpCost

/-! The two vanishing boundary terms in the damped Gamma integral. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Jump

open Bromwich Emission EvenIntegral

variable {a : Data} {b : Setup} {Y : Inner} {γ x y t v u r B C M : ℝ} {z c w h k : ℂ}

def boundary (c : ℂ) (t : ℝ) := (↑(t^(-2/3:ℝ)):ℂ)*(1-Complex.exp (-(c*t)))

lemma boundary_zero (c : ℂ) : boundary c 0 = 0 := by simp [boundary]

lemma boundary_norm (hc : 0 ≤ c.re) (ht : 0 < t) :
    ‖boundary c t‖ ≤ 2*t^(-(2/3):ℝ) ∧ ‖boundary c t‖ ≤ 2*‖c‖*t^(1/3:ℝ) := by
  have hh := exp_bound (z := c*t) (by simpa using mul_nonneg hc ht.le)
  have hp := Real.rpow_nonneg ht.le (-2/3)
  rw [boundary,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp]
  refine ⟨(mul_le_mul_of_nonneg_left hh.1 hp).trans_eq (by rw [neg_div,mul_comm]),?_⟩
  apply (mul_le_mul_of_nonneg_left hh.2 hp).trans_eq
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.le,
    show (1/3:ℝ)=-2/3+1 by norm_num,Real.rpow_add_one ht.ne']
  ring

lemma boundary_cont (hc : 0 ≤ c.re) : ContinuousWithinAt (boundary c) (Ici 0) 0 := by
  rw [← continuousWithinAt_Ioi_iff_Ici,ContinuousWithinAt,boundary_zero]
  have ht : Tendsto (fun t : ℝ => 2*‖c‖*t^(1/3:ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow (by norm_num : (1/3:ℝ) ≠ 0),mul_zero] using
      ((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/3)).continuousWithinAt
        (x := 0) (s := Ioi 0) |>.tendsto).const_mul (2*‖c‖)
  exact squeeze_zero_norm' (Drift.small.mono fun _ hs => (boundary_norm hc hs.1).2) ht

lemma boundary_limit (hc : 0 ≤ c.re) : Tendsto (boundary c) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 2/3)).const_mul 2
  rw [mul_zero] at ht
  exact squeeze_zero_norm' ((eventually_gt_atTop 0).mono fun _ hs => (boundary_norm hc hs).1) ht

lemma ray_int (hc : 0 < c.re) (hh : 1 ≤ ‖c‖) :
    IntegrableOn (fun t : ℝ => diffKernel (c*t)) (Ioi (0:ℝ)) := by
  have hr (t : ℝ) (ht : 0 < t) : 0 < (c*t).re := by
    simpa using mul_pos hc ht
  have h : ContinuousOn (fun t : ℝ => diffKernel (c*t)) (Ioi (0:ℝ)) :=
    fun t ht => ((diff_cont (Complex.mem_slitPlane_iff.mpr (Or.inl (hr t ht)))).comp (f := fun t : ℝ => c*t)
      (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  apply cost_int.mono' (h.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  apply diff_bound (hr t ht).le ht
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (le_of_lt ht)]
  exact le_mul_of_one_le_left (le_of_lt ht) hh

end Jump
end DelayedHopf
