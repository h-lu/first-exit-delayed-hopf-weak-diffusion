module

public import HopfSolutions.Proof.Early
public import HopfSolutions.Proof.Projected

/-! Uniform √η bound throughout the physical history, up to a fixed positive carrier time. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Initial


open Band
variable {a : Data}

lemma mode_history {η s t : ℝ} (ha : a.Valid) (he : 0 < η) (h1 : η ≤ 1) (j : ℤ)
    (hs : s ∈ a.window) (ht : s ≤ t) :
    ‖lin a η s j‖ ≤ η ^ 2 * errorWeight a j + ‖beam a η (t) j‖ := by
  have hd : 0 ≤ Real.sqrt (2 * π) * (a.D * (j:ℝ)^2 + 1) := by have := ha.D_pos; positivity
  have hu : η ^ 2 * (2 * tailWeight a j * fhat a j) ≤ η ^ 2 * errorWeight a j :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hd) (ha.fhat_pos _).le) (sq_nonneg _)
  rcases le_total s (zeta a η j).re with hj|hj
  · exact (mode_before ha he h1 j hs hj).trans (hu.trans (le_add_of_nonneg_right (norm_nonneg _)))
  · exact (norm_le_norm_sub_add _ (beam a η s j)).trans
      (add_le_add ((mode_after ha he h1 j hs hj).trans hu) (beam_mono ha he j hj ht))


lemma history (ha : a.Valid) {B : ℝ} (hB : 0 < B) :
    ∃ C > (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ u, Mild a η 0 u →
      ∀ s ∈ Icc (-a.T) (slow a η B), ‖u s‖ ≤ C * Real.sqrt η := by
  obtain ⟨K,hK,h⟩ := F_upper ha B
  have hr := rate_pos ha
  have hg := G_sum (by positivity : 0 < rate a/4)
  let E := ∑' j, errorWeight a j
  let W := 2 * ∑' j, G (rate a/4) j
  have hE : 0 < E := (errorWeight_summable ha).tsum_pos
    (fun j => (errorWeight_pos ha j).le) 0 (errorWeight_pos ha 0)
  have hW : 0 ≤ W := mul_nonneg zero_le_two (tsum_nonneg (fun j => (G_pos _ _).le))
  refine ⟨E+Real.exp (a.M*B)*K*W,by positivity,?_⟩
  filter_upwards [uniform.mp h,eta_small,slow_window ha B,
    (linCenter_large ha).eventually (eventually_ge_atTop 0)] with η hh he hw hl u hu s hs
  have hη := he.1
  have ht : B ∈ Icc 0 (linCenter a η+B) := ⟨hB.le,le_add_of_nonneg_left hl⟩
  have hs' : s ∈ a.window := ⟨hs.1,hs.2.trans (hw B ht).1.2⟩
  have hsum := ((errorWeight_summable ha).hasSum.mul_left (η^2)).add
    ((two_sum hg (N a η)).mul_left (factor a η B * K))
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro X
  refine le_trans ?_ (show η^2 * E + factor a η B * K * W ≤
      (E + Real.exp (a.M*B)*K*W) * Real.sqrt η from ?_)
  · apply (lin_hasSum ha hη hu hs' X).norm_le_of_bounded hsum
    intro j
    rw [norm_mul,norm_wave,mul_one]
    refine (mode_history ha hη he.2.1 j hs' hs.2).trans (add_le_add le_rfl ?_)
    rw [beam_factor ha hη,mul_assoc]
    exact mul_le_mul_of_nonneg_left (two_bound hK (hh _ ht) j) (factor_pos _ _ _).le
  · rw [factor_eq ha hη]
    have h₁ : η^2 ≤ Real.sqrt η := le_trans (by nlinarith [he.2.1] : η^2 ≤ η)
      (eta_sqrt ⟨hη,he.2.1⟩)
    nlinarith only [mul_le_mul_of_nonneg_right h₁ hE.le]

end Initial
end DelayedHopf
