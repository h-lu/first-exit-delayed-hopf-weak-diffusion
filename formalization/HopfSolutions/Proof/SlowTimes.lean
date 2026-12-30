module

public import HopfSolutions.Proof.Sites

/-! The positive slow window and the exact relation between the square root amplitude and the carrier clock. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf


variable {a : Data}

lemma s₀_lower (ha : a.Valid) : ∀ᶠ η in 𝓝[>] (0 : ℝ), a.p < s₀ a η := by
  have hB := ha.B_pos
  have hM := ha.M_pos
  have h : Tendsto (fun η : ℝ => a.p*a.H^2*η) (𝓝[>] 0) (𝓝 0) := by
    simpa using eta_tendsto.const_mul (a.p*a.H^2)
  filter_upwards [eta_small, h.eventually (gt_mem_nhds (by linarith : 0 < 4 * a.B))]
    with η he hh
  have hη := he.1
  have hL : 0 < L η := by linarith [he.2.2.1]
  have h' : a.p * a.H ^ 2 * η ^ 2 / 4 < a.B * η := by
    linarith [mul_lt_mul_of_pos_right hh hη]
  unfold s₀
  exact lt_add_of_lt_of_nonneg (by linarith) (by positivity)

lemma tendsto_s₀ (a : Data) : Tendsto (s₀ a) (𝓝[>] (0 : ℝ)) (𝓝 a.p) := by
  have h := (((tendsto_const_nhds (x := a.p)).add (eta_tendsto.const_mul a.B)).sub
    (((eta_tendsto.pow 2).const_mul (a.p * a.H^2)).div_const 4)).add
      (((eta_tendsto.pow 2).mul tendsto_eta_L).const_mul (15/(2*a.M)))
  simp only [mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0),zero_div,sub_zero] at h
  exact h.congr (fun η => by unfold s₀; ring)

lemma tendsto_slow_center (a : Data) (C : ℝ) :
    Tendsto (fun η => slow a η (linCenter a η + C)) (𝓝[>] (0 : ℝ)) (𝓝 a.p) := by
  have h := (tendsto_s₀ a).add ((((eta_tendsto.pow 2).mul tendsto_eta_L).div_const (2*a.M)).add
    ((eta_tendsto.pow 3).mul_const C))
  simp only [mul_zero,add_zero,zero_pow (by decide : 3 ≠ 0),zero_mul,zero_div] at h
  exact h.congr (fun η => by unfold slow linCenter; ring)

lemma slow_zero (a : Data) (η : ℝ) : slow a η 0 = s₀ a η := by simp [slow]

lemma slow_window (ha : a.Valid) (C : ℝ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 (linCenter a η + C),
      slow a η t ∈ a.window ∧ a.p ≤ slow a η t := by
  filter_upwards [s₀_lower ha,eta_small,(tendsto_slow_center a C).eventually
    (ge_mem_nhds (by linarith : a.p < a.p + 1))] with η hh he hc t ht
  have h := (slow_mono (a := a) he.1).monotone ht.1
  rw [slow_zero] at h
  exact ⟨⟨by linarith [ha.T_pos,ha.p_pos],((slow_mono he.1).monotone ht.2).trans hc⟩,
    hh.le.trans h⟩

lemma slow_interval (ha : a.Valid) (C : ℝ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 ∈ Icc 0 (linCenter a η + C) :=
  ((linCenter_large ha).eventually (eventually_ge_atTop (-C))).mono
    (fun η h => ⟨le_rfl,by linarith⟩)

def factor (a : Data) (η t : ℝ) := Real.exp (a.M * (t - linCenter a η))

lemma factor_eq (ha : a.Valid) {η : ℝ} (he : 0 < η) (t : ℝ) :
    factor a η t = Real.sqrt η * Real.exp (a.M*t) := by
  have hm := ha.M_pos
  have hh : a.M * (t-linCenter a η) = Real.log η / 2 + a.M*t := by
    rw [linCenter,L_eq]
    field_simp
    ring
  rw [factor,hh,Real.exp_add,← Real.log_sqrt he.le,Real.exp_log (by positivity)]

lemma factor_pos (a : Data) (η t : ℝ) : 0 < factor a η t := Real.exp_pos _

lemma factor_le (ha : a.Valid) {η C t : ℝ} (h : t ≤ linCenter a η + C) :
    factor a η t ≤ Real.exp (a.M*C) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) ha.M_pos.le)

lemma slow_diff (a : Data) {η : ℝ} (he : 0 < η) (t u : ℝ) :
    |slow a η t - slow a η u| = η^3 * |t-u| := by
  rw [slow,slow,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos (pow_pos he 3)]

end DelayedHopf
