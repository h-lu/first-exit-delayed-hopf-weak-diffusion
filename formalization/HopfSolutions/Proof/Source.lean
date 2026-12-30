module

public import HopfSolutions.Proof.Basic

/-! Summability, Fourier reconstruction and strict positivity of the full source. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf


variable {a : Data}

@[simp] theorem norm_wave (j : ℤ) (X : Space) : ‖fourier j X‖ = 1 := by
  simp [fourier_apply]

@[simp] theorem fhat_neg (a : Data) (j : ℤ) : fhat a (-j) = fhat a j := by
  simp [fhat]

@[simp] theorem fhat_zero (a : Data) : fhat a 0 = a.μ := by
  simp [fhat]

lemma fhat_le (ha : a.Valid) (j : ℤ) :
    fhat a j ≤ a.μ * Real.exp (-a.σ * |(j : ℝ)|) := by
  unfold fhat
  apply div_le_self (mul_nonneg ha.μ_pos.le (Real.exp_pos _).le)
  exact one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))

lemma exp_moment {r : ℝ} (hr : 0 < r) (d : ℕ) :
    Summable (fun j : ℤ => |(j : ℝ)| ^ d * Real.exp (-r * |(j : ℝ)|)) := by
  apply Summable.of_nat_of_neg <;>
    simpa using Real.summable_pow_mul_exp_neg_nat_mul d hr

lemma source_moment (ha : a.Valid) (d : ℕ) :
    Summable (fun j : ℤ => |(j : ℝ)| ^ d * fhat a j) := by
  refine ((exp_moment ha.σ_pos d).mul_left a.μ).of_nonneg_of_le
    (fun j => mul_nonneg (by positivity) (ha.fhat_pos j).le) (fun j => ?_)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (fhat_le ha j) (by positivity)

lemma source_summable (ha : a.Valid) : Summable (fhat a) := by
  simpa using source_moment ha 0

lemma source_hasSum (ha : a.Valid) (X : Space) :
    HasSum (fun j : ℤ => (fhat a j : ℂ) * fourier j X) (forcing a X) := by
  apply Summable.hasSum
  exact (source_summable ha).of_norm_bounded fun j => by
    simp [Complex.norm_real, Real.norm_of_nonneg (ha.fhat_pos j).le]

lemma source_taylor (ha : a.Valid) (X : Space) (d : ℕ) :
    Summable (fun j : ℤ => (fhat a j : ℂ) * charTaylor X j d) := by
  refine ((source_moment ha d).div_const (d.factorial : ℝ)).of_norm_bounded fun j => ?_
  simp only [charTaylor, norm_mul, norm_div, norm_pow, norm_wave, Complex.norm_I,
    Complex.norm_intCast, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg (ha.fhat_pos j).le, one_mul]
  rw [mul_div_assoc', mul_comm]

@[simp] theorem source_zero (a : Data) (X : Space) : sourceTaylor a X 0 = forcing a X := by
  simp [sourceTaylor, charTaylor, forcing]

lemma forcing_coeff (ha : a.Valid) :
    fourierCoeff (forcing a) = fun j => (fhat a j : ℂ) :=
  fourierCoeff_eq_of_hasSum fun x =>
    (source_hasSum ha x).congr_fun fun _ => mul_comm _ _

lemma forcing_real (a : Data) (X : Space) : (forcing a X).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  unfold forcing
  rw [Complex.conj_tsum]
  conv_rhs => rw [← (Equiv.neg ℤ).tsum_eq]
  exact tsum_congr fun j => by
    change _ = (fhat a (-j) : ℂ) * fourier (-j) X
    rw [map_mul, Complex.conj_ofReal, fhat_neg, fourier_neg]

private lemma tail_majorant (ha : a.Valid) (n : ℕ) :
    fhat a (↑n + 1) ≤ a.μ / (4 * (n + 1 : ℝ)) - a.μ / (4 * ((n : ℝ) + 1 + 1)) := by
  have hn : 0 ≤ (n : ℝ) := by positivity
  have hu := ha.μ_pos
  unfold fhat
  rw [Int.cast_add, Int.cast_one, Int.cast_natCast, abs_of_nonneg (by positivity)]
  have he : Real.exp (-a.σ * ((n : ℝ) + 1)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.σ_pos.le)
      (by positivity))
  calc
    _ ≤ a.μ / ((n : ℝ) + 1 + 1) ^ 4 := by
      rw [add_comm 1 ((n : ℝ) + 1)]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hu.le he) (by positivity)
    _ ≤ _ := by
      field_simp
      nlinarith [pow_nonneg hn 3, sq_nonneg (n : ℝ)]

lemma source_positive (ha : a.Valid) (X : Space) : 0 < (forcing a X).re := by
  let f (m : ℤ) := (fhat a m : ℂ) * fourier m X
  have hs : HasSum f (forcing a X) := source_hasSum ha X
  have hp : Summable (fun n : ℕ => f (n + 1) + f (-(n + 1))) := by
    simpa using (summable_nat_add_iff 1).mpr hs.nat_add_neg.summable
  let b (n : ℕ) := f ((n : ℤ) + 1) + f (-(n + 1))
  have eq : forcing a X = a.μ + ∑' n, b n := by
    have h := (hs.nat_add_neg.summable.tsum_eq_zero_add).symm.trans hs.nat_add_neg.tsum_eq
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, neg_zero] at h
    have h0 : f 0 = a.μ := by simp [f]
    change (f 0 + f 0) + ∑' n, b n = forcing a X + f 0 at h
    rw [h0] at h
    linear_combination -h
  have he : ‖∑' n, b n‖ ≤ a.μ / 2 := by
    refine (norm_tsum_le_tsum_norm hp.norm).trans (hp.norm.tsum_le_of_sum_range_le fun m => ?_)
    let g (n : ℕ) := a.μ / (4 * ((n : ℝ) + 1))
    calc
      _ ≤ ∑ n ∈ Finset.range m, 2 * (g n - g (n + 1)) := by
        refine Finset.sum_le_sum fun n _ => ?_
        refine (norm_add_le _ _).trans ?_
        have nf (j : ℤ) : ‖f j‖ = fhat a j := by
          simp [f, Complex.norm_real, Real.norm_of_nonneg (ha.fhat_pos j).le]
        rw [nf, nf, fhat_neg, ← two_mul]
        exact mul_le_mul_of_nonneg_left (by simpa [g] using tail_majorant ha n) (by norm_num)
      _ ≤ _ := by
        rw [← Finset.mul_sum, Finset.sum_range_sub']
        have hgm : 0 ≤ g m := div_nonneg ha.μ_pos.le (by positivity)
        have hg0 : g 0 = a.μ / 4 := by simp [g]
        linarith
  rw [eq, Complex.add_re, Complex.ofReal_re]
  linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans he)).1, ha.μ_pos]

end DelayedHopf
