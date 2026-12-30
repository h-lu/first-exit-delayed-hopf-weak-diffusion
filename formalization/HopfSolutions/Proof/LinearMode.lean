module

public import HopfSolutions.Proof.Duhamel

/-! Linear variation of constants and uniform mode bounds on the fixed slow interval. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf


variable {a : Data} {η : ℝ}

lemma phase_re (a : Data) (η : ℝ) (j : ℤ) (s : ℝ) :
    (phase a η j s).re =
      ((s - (zeta a η j).re) ^ 2 - (omega a η j) ^ 2) / (2 * eps η) := by
  unfold phase
  rw [show (2 : ℂ) * eps η = ((2 * eps η : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re]
  simp [pow_two, zeta]

lemma kernel_norm (a : Data) (η : ℝ) (j : ℤ) (s r : ℝ) :
    ‖kernel a η j s r‖ = Real.exp
      (((s - (zeta a η j).re) ^ 2 - (r - (zeta a η j).re) ^ 2) / (2 * eps η)) := by
  rw [kernel_eq, Complex.norm_exp, Complex.sub_re, phase_re, phase_re]
  congr 1
  ring

lemma zeta_re (a : Data) (η : ℝ) (j : ℤ) :
    (zeta a η j).re = a.p * (1 - omega a η j) := by simp [zeta]

lemma zeta_re' (ha : a.Valid) (η : ℝ) (j : ℤ) :
    (zeta a η j).re = a.R * eps η * (j : ℝ) ^ 2 := by
  rw [zeta_re, omega, ← ha.D_mul_p]
  ring

lemma kernel_bound (ha : a.Valid) (hη : 0 < η) (j : ℤ) {s r : ℝ} (hrs : r ≤ s)
    (hs : s ∈ a.window) :
    ‖kernel a η j s r‖ ≤ Real.exp ((a.p + 1) ^ 2 / (2 * eps η)) := by
  rw [kernel_norm, Real.exp_le_exp]
  apply div_le_div_of_nonneg_right _ (by have := eps_pos hη; positivity)
  let x := (zeta a η j).re
  have hx : 0 ≤ x := by
    dsimp [x]
    rw [zeta_re' ha]
    have := ha.R_pos
    have := eps_pos hη
    positivity
  by_cases h : x ≤ s
  · exact (sub_le_self _ (sq_nonneg _)).trans
      (pow_le_pow_left₀ (sub_nonneg.mpr h) ((sub_le_self _ hx).trans hs.2) _)
  · have hsr : (s - x) ^ 2 ≤ (r - x) ^ 2 := by
      rw [← neg_sq, ← neg_sq (r - x)]
      exact pow_le_pow_left₀ (by linarith) (by linarith) _
    exact (sub_nonpos.mpr hsr).trans (sq_nonneg _)

/-- The exact frequency solution in (2.1). -/
def lin (a : Data) (η s : ℝ) (j : ℤ) : ℂ :=
  (fhat a j / η ^ 2 : ℝ) * Complex.exp (phase a η j s) *
    ∫ z in (-a.T)..s, Complex.exp (-phase a η j z)

lemma lin_integral (a : Data) (η s : ℝ) (j : ℤ) :
    lin a η s j = (fhat a j / η ^ 2 : ℝ) * ∫ z in (-a.T)..s, kernel a η j s z := by
  rw [lin, mul_assoc, ← intervalIntegral.integral_const_mul]
  simp_rw [kernel_eq, sub_eq_add_neg, Complex.exp_add]

lemma lin_drive (hη : 0 < η) (a : Data) (u : Trajectory) (s : ℝ) (j : ℤ) :
    lin a η s j = ∫ r in (-a.T)..s, drive a η 0 u j s r := by
  rw [lin_integral, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  have h : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
  simp only [drive, zero_mul, zero_add, eps]
  push_cast
  field_simp

lemma Mild.linear (hη : 0 < η) {u : Trajectory} (hu : Mild a η 0 u) {s : ℝ}
    (hs : s ∈ a.window) : fourierCoeff (u s) = lin a η s := by
  ext1 j
  exact (hu.2.2 s hs j).2.trans (lin_drive hη a u s j).symm

@[simp] lemma lin_start (a : Data) (η : ℝ) (j : ℤ) : lin a η (-a.T) j = 0 := by
  simp [lin]

/-- The non-autonomous time derivative, prior to summing the Fourier series. -/
def linD (a : Data) (η s : ℝ) (j : ℤ) : ℂ :=
  ((s : ℂ) - zeta a η j) / eps η * lin a η s j + (fhat a j / η ^ 2 : ℝ)

lemma lin_deriv (a : Data) (η s : ℝ) (j : ℤ) :
    HasDerivAt (fun t => lin a η t j) (linD a η s j) s := by
  have hc : Continuous (fun t => Complex.exp (-phase a η j t)) :=
    continuous_iff_continuousAt.mpr fun r => (phase_deriv a η j r).neg.cexp.continuousAt
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (-a.T) s)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  convert (((phase_deriv a η j s).cexp.const_mul ((fhat a j / η ^ 2 : ℝ) : ℂ)).mul hd) using 1
  · rfl
  simp only [linD, lin, Complex.exp_neg]
  have := Complex.exp_ne_zero (phase a η j s)
  field_simp

lemma lin_ode (hη : 0 < η) (a : Data) (s : ℝ) (j : ℤ) :
    eps η * linD a η s j = (s - zeta a η j) * lin a η s j + (η : ℂ) ^ 2 * fhat a j := by
  have h : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
  unfold linD eps
  push_cast
  field_simp

def linBound (a : Data) (η : ℝ) :=
  Real.exp ((a.p + 1) ^ 2 / (2 * eps η)) * (a.p + 1 + a.T) / η ^ 2

lemma lin_bound (ha : a.Valid) (hη : 0 < η) (j : ℤ) {s : ℝ} (hs : s ∈ a.window) :
    ‖lin a η s j‖ ≤ linBound a η * fhat a j := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := kernel a η j s) (a := -a.T) (b := s) (C := Real.exp ((a.p + 1)^2 / (2 * eps η)))
    (fun r hr => kernel_bound ha hη j (by rw [uIoc_of_le hs.1] at hr; exact hr.2) hs)
  rw [abs_of_nonneg (sub_nonneg.mpr hs.1), sub_neg_eq_add] at h
  rw [lin_integral, norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (div_nonneg (ha.fhat_pos j).le (sq_nonneg _))]
  calc
    _ ≤ fhat a j / η ^ 2 * (Real.exp ((a.p + 1) ^ 2 / (2 * eps η)) * (a.p + 1 + a.T)) := by
      have := ha.fhat_pos j
      gcongr
      exact h.trans (mul_le_mul_of_nonneg_left (add_le_add_left hs.2 _) (Real.exp_pos _).le)
    _ = _ := by unfold linBound; ring

lemma lin_summable_moment (ha : a.Valid) (hη : 0 < η) {s : ℝ} (hs : s ∈ a.window) (k : ℕ) :
    Summable fun j : ℤ => |(j : ℝ)| ^ k * ‖lin a η s j‖ := by
  refine ((source_moment ha k).mul_left (linBound a η)).of_nonneg_of_le
    (fun _ => by positivity) fun j => ?_
  rw [mul_left_comm (linBound a η)]
  exact mul_le_mul_of_nonneg_left (lin_bound ha hη j hs) (by positivity)

lemma lin_summable (ha : a.Valid) (hη : 0 < η) {s : ℝ} (hs : s ∈ a.window) :
    Summable (lin a η s) :=
  Summable.of_norm <| by simpa using lin_summable_moment ha hη hs 0

end DelayedHopf
