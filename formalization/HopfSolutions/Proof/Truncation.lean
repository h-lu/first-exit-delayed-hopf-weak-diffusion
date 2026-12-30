module

public import HopfSolutions.Proof.Polynomials
public import HopfSolutions.Proof.SlowTimes
public import HopfSolutions.Proof.LinearFlow

/-! Absolute tail estimates in the full linear PDE. No exchanges of asymptotic limits and Fourier series are needed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Band
variable {a : Data} {C : ℝ}


def G₁ (r : ℝ) (i : ℤ) := |(i : ℝ)| * G r i
lemma G₁_sum {r : ℝ} (hr : 0 < r) : Summable (G₁ r) := by
  unfold G₁
  simpa using G_moment hr 1
lemma G₁_nonneg (r : ℝ) (i : ℤ) : 0 ≤ G₁ r i := mul_nonneg (abs_nonneg _) (G_pos _ _).le

lemma tail_one {n i : ℤ} {d r : ℝ}
    (hn : 0 < n) (hd : (n:ℝ)⁻¹ ≤ d) (hi : n ≤ 2 * |i|) :
    G r i ≤ 2 * d * G₁ r i := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hi' : (n:ℝ) ≤ 2 * |(i : ℝ)| := by exact_mod_cast hi
  have h : 1 ≤ 2 * d * |(i:ℝ)| := by
    rw [inv_le_iff_one_le_mul₀ hp] at hd
    have hdp := pos_of_mul_pos_left (zero_lt_one.trans_le hd) hp.le
    linarith [mul_le_mul_of_nonneg_left hi' hdp.le]
  unfold G₁
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (G_pos _ _).le h

lemma tail_two {η : ℝ} {j : ℤ} {r : ℝ} (hn : 0 < N a η)
    (hd : (N a η : ℝ)⁻¹ ≤ 4 * Real.sqrt a.D * η ^ 2) (hj : j ∉ indices a η) :
    two (N a η) (G r) j ≤ 2 * (4 * Real.sqrt a.D * η ^ 2) * two (N a η) (G₁ r) j := by
  rcases outside hj with ⟨hu,hv⟩
  rw [two,two,mul_add]
  exact add_le_add (tail_one hn hd hu) (tail_one hn hd hv)

lemma beam_factor (ha : a.Valid) {η : ℝ} (he : 0 < η) (t : ℝ) (j : ℤ) :
    ‖beam a η (slow a η t) j‖ = factor a η t * ‖F a η t j‖ := by
  rw [F_norm, factor_eq ha he, beam, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_assoc,← mul_assoc (Real.exp _),
    ← Real.exp_add,neg_mul,add_neg_cancel, Real.exp_zero,one_mul]

lemma cut_error (ha : a.Valid) (C : ℝ) :
    ∃ Z > (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 (linCenter a η + C),
      ∀ j : ℤ, ‖lin a η (slow a η t) j -
        restrict (indices a η) (beam a η (slow a η t)) j‖ ≤
        η ^ 2 * (errorWeight a j + Z * two (N a η) (G₁ (rate a/4)) j) := by
  obtain ⟨K,hK,h⟩ := F_upper ha C
  let Z := Real.exp (a.M*C) * K * 8 * Real.sqrt a.D
  have hD := ha.D_pos
  have hZ : 0 < Z := by unfold Z; positivity
  refine ⟨Z,hZ,?_⟩
  filter_upwards [uniform.mp h, N_bound ha, eta_small, slow_window ha C] with η hh hn he hw t ht j
  obtain ⟨hs,hp⟩ := hw t ht
  have hu := mode_error ha he.1 he.2.1 j hs hp
  rw [mul_add]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (beam a η (slow a η t) j) _).trans
  apply add_le_add hu
  by_cases hj : j ∈ indices a η
  · rw [restrict, ite_eq_left hj, sub_self, norm_zero]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg hZ.le (two_nonneg (G₁_nonneg _) _ _))
  rw [restrict, ite_eq_right hj, sub_zero, beam_factor ha he.1]
  apply (mul_le_mul (factor_le ha ht.2) (two_bound hK (hh t ht) j)
    (norm_nonneg _) (Real.exp_pos _).le).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (tail_two hn.2.1 hn.2.2 hj) hK.le) (Real.exp_pos _).le).trans
  unfold Z
  exact le_of_eq (by ring)

lemma lin_hasSum {η s : ℝ} {u : Trajectory} (ha : a.Valid) (he : 0 < η)
    (hu : Mild a η 0 u) (hs : s ∈ a.window) (X : Space) :
    HasSum (fun j => lin a η s j * fourier j X) (u s X) := by
  rw [hu.linear_eq ha he hs]
  exact synth_point (lin_summable ha he hs) X

lemma field_error (ha : a.Valid) (C : ℝ) :
    ∃ K > (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∀ u, Mild a η 0 u → ∀ t ∈ Icc 0 (linCenter a η + C), ∀ X : Space,
      ‖u (slow a η t) X - Real.sqrt η • join (N a η) (incident a η t) X‖ ≤ K * η ^ 2 := by
  obtain ⟨Z,hZ,h⟩ := cut_error ha C
  have hr := rate_pos ha
  have hG := G₁_sum (by positivity : 0 < rate a/4)
  let k := (∑' j, errorWeight a j) + Z * (2 * ∑' i, G₁ (rate a/4) i)
  refine ⟨max k 1,lt_max_of_lt_right zero_lt_one,?_⟩
  filter_upwards [h, eta_small,slow_window ha C] with η hh he hw u hu t ht X
  rw [join_beam]
  have hz := (lin_hasSum ha he.1 hu (hw t ht).1 X).sub
    (poly_hasSum (indices a η) (beam a η (slow a η t)) X)
  have hr' := ((errorWeight_summable ha).hasSum.add ((two_sum hG (N a η)).mul_left Z)).mul_left
    (η ^ 2)
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left k 1) (sq_nonneg _))
  rw [mul_comm k]
  apply hz.norm_le_of_bounded hr'
  intro j
  rw [← sub_mul, norm_mul, norm_wave, mul_one]
  exact hh t ht j

/-- The full linear representation and uniform two-band error in Proposition 2.4. -/
theorem linearModes (ha : a.Valid) : LinearModes a := by
  intro C _
  obtain ⟨K,hK,h⟩ := field_error ha C
  refine ⟨K,hK,?_⟩
  filter_upwards [h, eta_small,slow_window ha C] with η hh he hw
  refine ⟨linear_wellPosed ha he.1, fun u hu => ⟨?_,fun t ht => ⟨(hw t ht).1,hh u hu t ht⟩⟩⟩
  intro s hs j
  exact congrFun (hu.linear he.1 hs) j

end Band
end DelayedHopf
