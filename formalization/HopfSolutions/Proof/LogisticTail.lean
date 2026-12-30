module

public import HopfSolutions.Proof.LogisticElapsed
public import HopfSolutions.Proof.FastScale

/-! The logistic remainder past the logarithmic window and its comparison with the plateau. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Logistic

variable {a : Data} {b : Setup} {η χ χ₀ c h k K B v p P ρ s t y z x r l M D w : ℝ}
variable {X : Space} {u : Trajectory} {e : Extraction} {d : ℕ} {V : Variations}

lemma gap_bound (hp : 0 < P) (hx : 0 < x) :
    |P - curve P x| ≤ P^2*(x⁻¹)^2 := by
  rw [abs_of_pos (sub_pos.mpr (curve_upper hp x)),curve,inv_pow,← div_eq_mul_inv]
  have h : P - P*x^2/(P+x^2) = P^2/(P+x^2) := by field_simp; ring
  rw [h]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

lemma gap_late (ha : a.Valid) (he : 0 < η) (hp : plateau a η ≤ 2)
    (hv : 0 < v) (hl : (1/a.p)*L η ≤ l) :
    |plateau a η - curve (plateau a η) (v*Real.exp (a.p*l))| ≤ (4*(v⁻¹)^2)*η^2 := by
  have hp' := ha.plateau_pos he
  have ht : L η ≤ a.p*l := by
    rw [one_div,inv_mul_le_iff₀ ha.p_pos] at hl
    exact hl
  have hx : (Real.exp (a.p*l))⁻¹ ≤ η := by
    rw [← Real.exp_neg,L_eq] at *
    exact (Real.exp_le_exp.mpr (by linarith : -(a.p*l) ≤ Real.log η)).trans_eq
      (Real.exp_log he)
  apply (gap_bound hp' (mul_pos hv (Real.exp_pos _))).trans
  rw [mul_inv,mul_pow,← mul_assoc]
  have h₂ : plateau a η ^ 2 ≤ 4 := by nlinarith only [hp',hp]
  exact mul_le_mul (mul_le_mul_of_nonneg_right h₂ (by positivity))
    (pow_le_pow_left₀ (by positivity) hx 2) (by positivity) (by positivity)

lemma negligible (v : ℝ) (hk : 0 < K) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), K*η^(3/2:ℝ)*(1+L η)+(4*(v⁻¹)^2)*η^2 ≤ δ*η := by
  have h : Tendsto (fun η => K*(√η*(Fast.terminal η+1)) + (4*(v⁻¹)^2)*η)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero,add_zero] using (Fast.sqrt_time.const_mul K).add (eta_tendsto.const_mul (4*(v⁻¹)^2))
  filter_upwards [h.eventually_le_const hd,eta_small] with η hh he
  have he' := he.1
  have hs : η^(3/2:ℝ) = √η*η := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add_one he'.ne']
    norm_num
  have ht : 1+L η ≤ Fast.terminal η+1 := by
    rw [Fast.terminal]
    nlinarith only [he.2.2.1]
  rw [hs]
  apply le_trans _ (mul_le_mul_of_nonneg_right hh he'.le)
  nlinarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ K*√η*η by positivity)]

end Logistic
end DelayedHopf
