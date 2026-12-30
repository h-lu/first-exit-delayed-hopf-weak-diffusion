module

public import HopfSolutions.Proof.EnvelopeCoeffs

/-! Integer windows, symmetry of the incident modes and the exact concentration statement. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Band
variable {a : Data} {C : ℝ}


def G (r : ℝ) (i : ℤ) := Real.exp (-r * (i : ℝ)^2)

lemma G_pos (r : ℝ) (i : ℤ) : 0 < G r i := Real.exp_pos _

lemma G_mono {r s : ℝ} (h : r ≤ s) (i : ℤ) : G s i ≤ G r i :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (sq_nonneg _))

@[simp] lemma G_neg (r : ℝ) (i : ℤ) : G r (-i) = G r i := by simp [G]
@[simp] lemma G_zero (r : ℝ) : G r 0 = 1 := by simp [G]

lemma G_moment {r : ℝ} (hr : 0 < r) (d : ℕ) :
    Summable (fun i : ℤ => |(i : ℝ)| ^ d * G r i) := by
  refine (exp_moment hr d).of_nonneg_of_le
    (fun i => mul_nonneg (by positivity) (G_pos _ _).le) (fun i => ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hr.le)
  have hi : |i| ≤ i ^ 2 := by
    rw [← sq_abs]
    rcases eq_or_ne |i| 0 with h|h
    · simp [h]
    · have ha := abs_nonneg i
      exact le_self_pow₀ (by omega) (by decide)
  exact_mod_cast hi

lemma G_sum {r : ℝ} (hr : 0 < r) : Summable (G r) := by
  simpa using G_moment hr 0

lemma mem_offsets {η : ℝ} {i : ℤ} :
    i ∈ offsets a η ↔ 2 * |i| < N a η := by
  unfold offsets
  rw [Finset.mem_Icc,← abs_le]
  omega

lemma zero_offset {η : ℝ} (hn : 0 < N a η) : 0 ∈ offsets a η :=
  mem_offsets.mpr (by simpa)

lemma abs_offset {η : ℝ} {i : ℤ} (hi : i ∈ offsets a η) :
    -(N a η) < i ∧ i < N a η := by
  have h := mem_offsets.mp hi
  have u := neg_le_abs i
  have v := le_abs_self i
  omega

lemma pos_offset {η : ℝ} {i : ℤ} (hi : i ∈ offsets a η) : 0 < N a η + i :=
  by have := (abs_offset hi).1; omega

lemma neg_offset {η : ℝ} {i : ℤ} (hi : i ∈ offsets a η) : -N a η + i < 0 := by
  have := (abs_offset hi).2
  omega

lemma F_even (a : Data) (η t : ℝ) (j : ℤ) : F a η t (-j) = F a η t j := by
  simp [F,incidentCoeff,zeta,omega]

lemma translate_weight (a : Data) (r η t : ℝ) (i : ℤ) :
    weight (m a) (-r) ⟨η,t,N a η + i⟩ = G r i := by
  simp [weight,m,G]

lemma signed_G {η t r K : ℝ}
    (h : ∀ j : ℤ, 0 ≤ j → ‖F a η t j‖ ≤ K * weight (m a) (-r) ⟨η,t,j⟩)
    (s : Side) {i : ℤ} (hi : i ∈ offsets a η) :
    ‖F a η t (s.sign * N a η + i)‖ ≤ K * G r i := by
  cases s with
  | plus =>
    simp only [Side.sign,one_mul,← translate_weight a r η t i]
    exact h _ (pos_offset hi).le
  | minus =>
    have hj : 0 ≤ N a η + -i := by have := (abs_offset hi).2; omega
    have he := h _ hj
    rw [translate_weight, G_neg] at he
    rw [Side.sign, neg_one_mul,show -N a η + i = -(N a η + -i) by omega, F_even]
    exact he

lemma F_zero (a : Data) (η : ℝ) (j : ℤ) : F a η 0 j = incidentCoeff a η (s₀ a η) j :=
  by simp [F,slow]

/-- Full GaussianBands component of the entrance target, with the same k in the two places. -/
theorem gaussianBands (ha : a.Valid) : GaussianBands a := by
  obtain ⟨U,hU,hu⟩ := F_upper ha 1
  obtain ⟨V,hV,hv⟩ := F_asymptotic ha 1
  obtain ⟨b,hb,hb'⟩ := F_lower ha 1
  have hr := rate_pos ha
  let r := min b (rate a / 4)
  let K := max U V
  have hK : 0 < K := lt_max_of_lt_left hU
  have hr' : 0 < r := lt_min hb (by positivity)
  refine ⟨r,K,hr',hK,?_⟩
  filter_upwards [uniform.mp hu,uniform.mp hv,hb',eta_small,
    (linCenter_large ha).eventually (eventually_ge_atTop 0)] with η h₁ h₂ h₃ he hc
  have ht : 0 ∈ Icc 0 (linCenter a η + 1) := ⟨le_rfl, by linarith⟩
  dsimp only
  refine ⟨(min_le_left _ _).trans (by simpa only [F_zero] using h₃ 0 ht),?_⟩
  intro i hi
  have hl : 0 < L η := by linarith [he.2.2.1]
  have hη := he.1
  have hm : r ≤ rate a / 4 := min_le_right _ _
  constructor
  · intro s
    rw [← F_zero]
    exact (signed_G (h₁ 0 ht) s hi).trans
      (mul_le_mul (le_max_left U V) (G_mono hm i) (G_pos _ _).le hK.le)
  · have h := h₂ 0 ht _ (pos_offset hi).le
    rw [translate_weight] at h
    simp only [δ, F_zero, ← mul_assoc] at h
    exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right U V) hη.le) hl.le)
      (G_mono (by linarith : r ≤ rate a / 2) i) (G_pos _ _).le (by positivity))

end Band
end DelayedHopf
