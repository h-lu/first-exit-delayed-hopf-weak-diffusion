module

public import HopfSolutions.Proof.ArcOdd

/-! Power bounds for potentially nonsymmetric normalized odd spectra. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


variable {w : ℂ} {i : Side} {A : Spectrum} {x : ℝ}

def pow7 (x : ℝ) := x^(7/4:ℝ)
lemma pow7_nn (hx : 0 ≤ x) : 0 ≤ pow7 x := Real.rpow_nonneg hx _
lemma pow7_cont : Continuous pow7 := Real.continuous_rpow_const (by norm_num)

lemma pow7_limit :
    Tendsto (fun x : ℝ => x^(1/4:ℝ)*(1+|Real.log x|^2)) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ) < 1/8)
  have k : Tendsto (fun x : ℝ => x^(1/4:ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0)] using
      (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/4)).continuousWithinAt
        (x := 0) (s := Ioi 0) |>.tendsto
  apply (show Tendsto (fun x : ℝ => x^(1/4:ℝ)+(Real.log x*x^(1/8:ℝ))^2)
      (𝓝[>] 0) (𝓝 0) by simpa using k.add (h.pow 2)).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [mul_pow,sq_abs,← Real.rpow_mul_natCast (le_of_lt hx)]
  norm_num
  ring

lemma pow7_eventually : ∀ᶠ x in 𝓝[>] (0:ℝ), x^2*(1+|Real.log x|^2) ≤ pow7 x := by
  filter_upwards [pow7_limit.eventually (gt_mem_nhds one_pos),self_mem_nhdsWithin] with x hx hp
  have h : x^2 = pow7 x*x^(1/4:ℝ) := by
    rw [pow7,← Real.rpow_add hp]
    norm_num
  rw [h,mul_assoc]
  exact mul_le_of_le_one_right (pow7_nn (le_of_lt hp)) hx.le

lemma origin_cont (w : ℂ) (i : Side) : Continuous (origin w i) := by
  have := ent_cont
  unfold origin start
  fun_prop

lemma origin_zero (w : ℂ) (i : Side) : origin w i 0 = e := by
  simp [origin,start,ent]

lemma fund_norm_le {a : Modes} {M : ℝ} (h : ∀ n, |n| = 1 → ‖a n‖ ≤ M) :
    ‖P a‖ ≤ M*2 := by
  rw [← e_norm]
  apply norm_le_of_sum ((mass e).mul_left _)
  intro n
  rw [P_apply,e,twin_apply one_pos]
  split_ifs with hn
  · simpa using h n hn
  simp

lemma Kind.sub {a b : Modes} {k : ℤ} (ha : Kind k a) (hb : Kind k b) : Kind k (a-b) := by
  intro n hn; rw [sub_apply,ha n hn,hb n hn,sub_zero]

lemma origin_parity (w : ℂ) (i : Side) (x : ℝ) : Kind 1 (origin w i x) :=
  ((start_shape w x i).add (shape_e.scale _)).parity

lemma power_near (h : OddOrigin w (channel w i) A)
    (hp : ∀ x ∈ Icc (0:ℝ) 1, Kind 1 (A x)) :
    ∃ D ≥ 0, ∀ᶠ x in 𝓝[>] (0:ℝ), ‖A x-origin w i x‖ ≤ D*pow7 x := by
  obtain ⟨K,hK,hA⟩ := h.2
  refine ⟨4*K,by positivity,?_⟩
  filter_upwards [hA,pow7_eventually,Ioo_mem_nhdsGT one_pos] with x h hx hx'
  apply ((hp x ⟨hx'.1.le,hx'.2.le⟩).sub (origin_parity w i x)).bound.trans
  have h₁ := fund_norm_le (a := A x-origin w i x) (M := K*x^2*(1+|Real.log x|^2))
    (fun n hn => by rw [sub_apply,origin_eq]; exact h.1 n hn)
  rw [high_diff]
  apply (add_le_add h₁ h.2).trans
  linarith only [mul_le_mul_of_nonneg_left hx hK.le,
    mul_nonneg (mul_nonneg hK.le (sq_nonneg x)) (sq_nonneg (|Real.log x|-1)),
    mul_nonneg (mul_nonneg hK.le (sq_nonneg x)) (sq_nonneg |Real.log x|),
    mul_nonneg (mul_nonneg hK.le (sq_nonneg x)) (abs_nonneg (Real.log x))]

end Arc
end DelayedHopf
