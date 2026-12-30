module

public import HopfSolutions.Proof.KernelTail

/-! Uniform O(η²) error between the true coefficient and the whole-line term at and after p. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf


variable {a : Data} {η s : ℝ}

lemma Data.Valid.T_bound (ha : a.Valid) : a.p + 1 < a.T := by
  have hp := ha.p_pos
  have h := (lt_min_iff.mp ha.2.2.2.2.2.2.2).1
  rw [div_lt_iff₀ (sub_pos.mpr ha.one_lt_T)] at h
  apply lt_of_mul_lt_mul_left _ hp.le
  nlinarith [ha.p_lt_q, mul_pos (sub_pos.mpr ha.p_lt_q) (show 0 < a.p + 1 by linarith)]

lemma integral_error (ha : a.Valid) (hη : 0 < η) (h1 : η ≤ 1) (j : ℤ)
    (hs : s ∈ a.window) (hs' : (zeta a η j).re ≤ s) :
    ‖(∫ x in (-a.T)..s, kernel a η j s x) -
      (((Real.sqrt (2 * π) * η ^ 2 : ℝ) : ℂ) * Complex.exp (phase a η j s))‖ ≤
        2 * tailWeight a j * eps η := by
  have hz : 0 ≤ (zeta a η j).re := by
    rw [zeta_re' ha]
    exact mul_nonneg (mul_nonneg ha.R_pos.le (eps_pos hη).le) (sq_nonneg _)
  have hT : IsTail (zeta a η j).re s (-a.T) (-a.T) := by
    left
    refine ⟨by linarith [ha.T_pos], ?_⟩
    rw [← neg_sq (-a.T - _)]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hs') (by linarith [ha.T_bound,hs.2]) _
  refine le_of_tendsto ((full_limit hη a j s).const_sub _).norm ?_
  filter_upwards [eventually_ge_atTop a.T, eventually_ge_atTop s] with t ht ht'
  have hl := kernel_tail ha hη h1 (neg_le_neg ht)
    (show IsTail (zeta a η j).re s (-t) (-a.T) from Or.inl (hT.resolve_right (by
      rintro ⟨h,_⟩
      linarith [ha.T_pos])))
  have hr := kernel_tail ha hη h1 ht' (show IsTail (zeta a η j).re s s t from Or.inr ⟨hs',le_rfl⟩)
  have hc := (kernel_cont a η j s).intervalIntegrable (μ := volume)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc (-t) s) (hc s t),
      ← intervalIntegral.integral_add_adjacent_intervals (hc (-t) (-a.T)) (hc (-a.T) s)]
  rw [show ∀ a b c : ℂ, b - (a + b + c) = -(a+c) by intros; ring, norm_neg]
  exact (norm_add_le _ _).trans (by linarith)

def beam (a : Data) (η s : ℝ) (j : ℤ) :=
  (Real.sqrt η : ℂ) * incidentCoeff a η s j

def errorWeight (a : Data) (j : ℤ) :=
  (2 * tailWeight a j + Real.sqrt (2 * π) * (a.D * (j : ℝ) ^ 2 + 1)) * fhat a j

lemma errorWeight_pos (ha : a.Valid) (j : ℤ) : 0 < errorWeight a j := by
  unfold errorWeight
  have := ha.fhat_pos j
  have := ha.D_pos
  have := tailWeight_pos ha j
  positivity

lemma errorWeight_summable (ha : a.Valid) : Summable (errorWeight a) := by
  have h := ((source_summable ha).mul_left (6 + Real.sqrt (2 * π))).add
    ((source_moment ha 2).mul_left (2 * a.D * Real.exp 1 + Real.sqrt (2 * π) * a.D))
  refine h.congr fun j => ?_
  simp only [errorWeight, tailWeight, sq_abs]
  ring

lemma beam_formula (hη : 0 < η) (a : Data) (s : ℝ) (j : ℤ) :
    beam a η s j =
      ((Real.sqrt (2 * π) * fhat a j : ℝ) : ℂ) * Complex.exp (phase a η j s) := by
  rw [beam, ← full_normalized hη]
  have := Complex.ofReal_ne_zero.mpr hη.ne'
  push_cast
  field_simp

lemma norm_beam (ha : a.Valid) (hη : 0 < η) (s : ℝ) (j : ℤ) :
    ‖beam a η s j‖ = Real.sqrt (2 * π) * fhat a j * Real.exp (phase a η j s).re := by
  rw [beam_formula hη, norm_mul, Complex.norm_exp, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (ha.fhat_pos j).le)]

lemma scaled_error (ha : a.Valid) (hη : 0 < η) (j : ℤ) {x : ℂ}
    (h : ‖x‖ ≤ 2 * tailWeight a j * eps η) :
    ‖((fhat a j / η ^ 2 : ℝ) : ℂ) * x‖ ≤ η ^ 2 * (2 * tailWeight a j * fhat a j) := by
  have h0 : 0 ≤ fhat a j / η ^ 2 := div_nonneg (ha.fhat_pos j).le (sq_nonneg _)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
  apply (mul_le_mul_of_nonneg_left h h0).trans
  unfold eps
  exact le_of_eq (by field_simp)

lemma mode_after (ha : a.Valid) (hη : 0 < η) (h1 : η ≤ 1) (j : ℤ)
    (hs : s ∈ a.window) (hs' : (zeta a η j).re ≤ s) :
    ‖lin a η s j - beam a η s j‖ ≤ η ^ 2 * (2 * tailWeight a j * fhat a j) := by
  rw [lin_integral, beam, ← full_normalized hη, ← mul_sub]
  exact scaled_error ha hη j (integral_error ha hη h1 j hs hs')

lemma mode_before (ha : a.Valid) (hη : 0 < η) (h1 : η ≤ 1) (j : ℤ)
    (hs : s ∈ a.window) (hs' : s ≤ (zeta a η j).re) :
    ‖lin a η s j‖ ≤ η ^ 2 * (2 * tailWeight a j * fhat a j) := by
  rw [lin_integral]
  apply scaled_error ha hη
  have hc := kernel_tail ha hη h1 hs.1 (show IsTail (zeta a η j).re s (-a.T) s
    from Or.inl ⟨hs',le_rfl⟩)
  nlinarith [norm_nonneg (∫ x in (-a.T)..s, kernel a η j s x)]

lemma early_beam (ha : a.Valid) (hη : 0 < η) (h1 : η ≤ 1) (j : ℤ)
    (hp : a.p ≤ s) (hs : s ≤ (zeta a η j).re) :
    ‖beam a η s j‖ ≤ η ^ 2 * (Real.sqrt (2 * π) * (a.D * (j : ℝ) ^ 2 + 1) * fhat a j) := by
  have hv : 0 ≤ -omega a η j := by
    rw [zeta_re] at hs
    apply nonneg_of_mul_nonneg_right _ ha.p_pos
    nlinarith
  have hu : (s - (zeta a η j).re)^2 ≤ (omega a η j)^2 := by
    rw [← neg_sq, ← neg_sq (omega _ _ _)]
    refine pow_le_pow_left₀ (by linarith) ?_ _
    rw [zeta_re]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha.p_lt_one.le) hv]
  have hE : Real.exp (phase a η j s).re ≤ 1 := by
    rw [Real.exp_le_one_iff, phase_re]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) (by have := eps_pos hη; positivity)
  have hd : 1 ≤ η ^ 2 * (a.D * (j : ℝ) ^ 2 + 1) := by
    have he : η ^ 4 ≤ η ^ 2 := pow_le_pow_of_le_one hη.le h1 (by decide)
    unfold omega eps at hv
    nlinarith [mul_le_mul_of_nonneg_right he (mul_nonneg ha.D_pos.le (sq_nonneg (j : ℝ))),
      sq_nonneg η]
  rw [norm_beam ha hη]
  apply (mul_le_mul_of_nonneg_left (hE.trans hd) (mul_nonneg (Real.sqrt_nonneg _)
    (ha.fhat_pos j).le)).trans
  exact le_of_eq (by ring)

theorem mode_error (ha : a.Valid) (hη : 0 < η) (h1 : η ≤ 1) (j : ℤ)
    (hs : s ∈ a.window) (hp : a.p ≤ s) :
    ‖lin a η s j - beam a η s j‖ ≤ η ^ 2 * errorWeight a j := by
  have he : 0 ≤ η ^ 2 * (Real.sqrt (2 * π) * (a.D * (j : ℝ) ^ 2 + 1) * fhat a j) := by
    have := ha.D_pos
    have := ha.fhat_pos j
    positivity
  unfold errorWeight
  rcases le_total (zeta a η j).re s with h|h
  · linarith [mode_after ha hη h1 j hs h]
  · apply (norm_sub_le _ _).trans
    linarith [mode_before ha hη h1 j hs h, early_beam ha hη h1 j hp h]

end DelayedHopf
