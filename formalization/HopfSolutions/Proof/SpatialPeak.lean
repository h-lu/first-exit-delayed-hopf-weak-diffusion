module

public import HopfSolutions.Proof.SpatialTiming

/-! The first peak, its slow-time limit and vanishing RMS on the entire history. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Spatial

open Peak
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X Y : Space} {u : Trajectory} {i : Side} {j n : ℤ} {d m : ℕ} {e : Extraction}
variable {P h ε δ C H h₀ h₁ g₀ C₀ C₁ C₅ K₀ K₁ M₀ M₁ D₀ ρ₀ : ℝ}
variable {V : Variations} {J : Covers} {F G : Waves}
variable {f g : Space → ℝ} {S : Set Space}

lemma coarse (ha : a.Valid) (hs : SignalBounds a b χ₀ d)
    (hf : RefinedPeak a b χ₀ .mixed) (hρ : ρ ∈ Ioc 0 (√a.p)) :
    ∃ K > (0:ℝ), Uniform a χ₀ fun η _ u =>
      ∃ s, First a .peak u ρ s ∧ |s-sa a η| ≤ K*eps η*L η := by
  obtain ⟨_,K,_,hK,h₀⟩ := hs
  obtain ⟨M,hM,hm⟩ := offset a χ₀
  obtain ⟨C,hC,hc⟩ := shift_price ha (square_level hρ ha)
  refine ⟨1+K+C+M,by positivity,?_⟩
  filter_upwards [eta_small,h₀,hm,hc,hf _ hρ 1 zero_lt_one] with η he ht hz h₁ h₂ χ hχ u hu
  obtain ⟨_,_,_,_,h₃,h₄,_⟩ := ht _ hχ _ hu
  obtain ⟨_,_,s,h₅,h₆⟩ := h₂ _ hχ _ hu
  have hlo := le_mul_of_one_le_right hK.le he.2.2.1
  have h₇ := abs_le.mpr ⟨(neg_le_neg hlo).trans h₃,h₄⟩
  have h₈ := predicted he.1 h₇ (ρ := ρ) (x := 0) (by rwa [sub_zero] : |shift a η (ρ^2)-0| ≤ C*L η)
  rw [mul_zero,add_zero] at h₈
  have h₉ := ((abs_sub_le ..).trans (add_le_add h₆ h₈))
  refine ⟨s,h₅,((abs_sub_le ..).trans (add_le_add h₉ (hz _ hχ))).trans ?_⟩
  linarith only [le_mul_of_one_le_right (eps_pos he.1).le he.2.2.1]

theorem peak_law (ha : a.Valid) (hl : ClockExists a) (hs : SignalBounds a b χ₀ d)
    (hf : RefinedPeak a b χ₀ .mixed) (hq : Quiet a χ₀) (hρ : ρ ∈ Ioc 0 (√a.p)) :
    PeakLaw a χ₀ ρ := by
  obtain ⟨K,hK,h₀⟩ := coarse ha hs hf hρ
  obtain ⟨M,_,hm⟩ := offset a χ₀
  refine ⟨K,hK,fun δ hd => ?_⟩
  obtain ⟨r,hr,hh⟩ := hq (δ^2) (sq_pos_of_pos hd)
  filter_upwards [h₀,hm,hh,log_scale (K+M) hr,log_scale K zero_lt_one,near_limit hl 1 hd]
    with η h₁ h₂ h₃ h₄ h₅ h₆ χ hc u hu
  obtain ⟨s,hf',ht⟩ := h₁ _ hc _ hu
  refine ⟨s,hf',ht,h₆ _ (ht.trans h₅),fun t hy => ?_⟩
  have hs' : s ≤ stamp a η χ r := by
    rw [stamp]
    linarith only [h₄,(abs_le.mp ht).2,(abs_le.mp (h₂ _ hc)).1]
  exact (Real.sqrt_lt' hd).mpr (h₃ _ hc _ hu _ ⟨hy.1,hy.2.trans hs'⟩)

end Spatial
end DelayedHopf
