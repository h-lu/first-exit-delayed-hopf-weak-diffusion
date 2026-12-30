module

public import HopfSolutions.Proof.Truncation

/-! Exclusion of an earlier crossing for the true field on the whole interval up to the reference time. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Band
variable {a : Data} {C : ℝ}


lemma beam_mono {η s t : ℝ} (ha : a.Valid) (he : 0 < η) (j : ℤ)
    (hs : (zeta a η j).re ≤ s) (ht : s ≤ t) :
    ‖beam a η s j‖ ≤ ‖beam a η t j‖ := by
  rw [norm_beam ha he, norm_beam ha he, phase_re,phase_re]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.sqrt_nonneg _) (ha.fhat_pos _).le)
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (mul_pos zero_lt_two (eps_pos he)).le
  exact sub_le_sub (pow_le_pow_left₀ (sub_nonneg.mpr hs) (sub_le_sub_right ht _) 2) le_rfl

lemma mode_early {η s : ℝ} (ha : a.Valid) (he : 0 < η) (h1 : η ≤ 1) (j : ℤ)
    (hs : s ∈ a.window) (ht : s ≤ s₀ a η) :
    ‖lin a η s j‖ ≤ η ^ 2 * errorWeight a j + ‖beam a η (s₀ a η) j‖ := by
  have hd : 0 ≤ Real.sqrt (2 * π) * (a.D * (j:ℝ)^2 + 1) := by have := ha.D_pos; positivity
  have hu : η ^ 2 * (2 * tailWeight a j * fhat a j) ≤ η ^ 2 * errorWeight a j :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hd) (ha.fhat_pos _).le) (sq_nonneg _)
  rcases le_total s (zeta a η j).re with hj|hj
  · exact (mode_before ha he h1 j hs hj).trans (hu.trans (le_add_of_nonneg_right (norm_nonneg _)))
  · exact (norm_le_norm_sub_add _ (beam a η s j)).trans
      (add_le_add ((mode_after ha he h1 j hs hj).trans hu) (beam_mono ha he j hj ht))

lemma early_field (ha : a.Valid) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ u, Mild a η 0 u → ∀ s ∈ a.window, s ≤ s₀ a η → ‖u s‖ < ρ := by
  obtain ⟨K,hK,h⟩ := F_upper ha 1
  have hr := rate_pos ha
  have hg := G_sum (by positivity : 0 < rate a / 4)
  have ht : Tendsto (fun η => η^2 * (∑' j, errorWeight a j) +
      Real.sqrt η * K * (2 * ∑' j, G (rate a/4) j)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using ((eta_tendsto.pow 2).mul_const (∑' j, errorWeight a j)).add
      ((eta_tendsto.sqrt.mul_const K).mul_const (2 * ∑' j, G (rate a/4) j))
  filter_upwards [uniform.mp h, eta_small,slow_interval ha 1, ht.eventually (gt_mem_nhds hρ)]
    with η hh he h₀ hl u hu s hs hs'
  have hsum := ((errorWeight_summable ha).hasSum.mul_left (η ^ 2)).add
    ((two_sum hg (N a η)).mul_left (Real.sqrt η * K))
  apply lt_of_le_of_lt _ hl
  apply (ContinuousMap.norm_le _ (by
    have := he.1
    have : 0 ≤ ∑' j, errorWeight a j := tsum_nonneg (fun j => (errorWeight_pos ha j).le)
    have : 0 ≤ ∑' j, G (rate a/4) j := tsum_nonneg (fun j => (G_pos (rate a/4) j).le)
    positivity)).mpr
  intro X
  apply (lin_hasSum ha he.1 hu hs X).norm_le_of_bounded hsum
  intro j
  rw [norm_mul, norm_wave, mul_one]
  apply (mode_early ha he.1 he.2.1 j hs hs').trans
  apply add_le_add le_rfl
  rw [beam,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),← F_zero,mul_assoc]
  exact mul_le_mul_of_nonneg_left (two_bound hK (hh 0 h₀) j) (Real.sqrt_nonneg _)

end Band
end DelayedHopf
