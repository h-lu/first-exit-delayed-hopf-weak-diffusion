module

public import HopfSolutions.Proof.InvertNominal

/-! Converting the refined RMS expansion to the nominal center and separating the hits. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Invert

open Peak Spatial
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X Y : Space} {u : Trajectory} {i : Side} {d : ℕ} {e : Extraction}
variable {P h ε δ C H h₀ h₁ g₀ C₀ C₁ C₅ K₀ K₁ M₀ M₁ D₀ ρ₀ : ℝ}
variable {V : Variations} {J : Covers} {F G : Waves}
variable {f g : ℝ → ℝ} {S : Set ℝ}

lemma rms_dist (he : 0 < η) (hl : 1 ≤ L η)
    (h₀ : |r-(stamp a η χ) H| ≤ K*eps η)
    (h₂ : |H-x| ≤ K*η*L η) (h₃ : |sc a η χ-sa a η| ≤ M*eps η*L η) :
    |r-(sa a η+η^3*x)| ≤ (M+2*K)*eps η*L η := by
  have h₄ := le_mul_of_one_le_right ((abs_nonneg _).trans h₀) hl
  have h₅ := mul_le_mul_of_nonneg_left h₂ (pow_pos he 3).le
  rw [show η^3*|H-x| = |η^3*(H-x)| by rw [abs_mul,abs_of_pos (pow_pos he 3)]] at h₅
  rw [stamp,eps] at h₀
  rw [eps] at h₃ h₄ ⊢
  apply abs_le.mpr
  constructor <;> linarith only [h₄,(abs_le.mp h₀).1,(abs_le.mp h₀).2,(abs_le.mp h₃).1,
    (abs_le.mp h₃).2,(abs_le.mp h₅).1,(abs_le.mp h₅).2]

lemma separation (he : 0 < η) (hl : 1 ≤ L η) (hM : 0 < M)
    (hz : x ∈ Icc l h₁)
    (hk : (K+M)*eps η*L η ≤ η^3*(l/2))
    (hp : |s-sa a η| ≤ M*eps η*L η)
    (hr : |r-(sa a η+η^3*x)| ≤ K*eps η*L η) :
    |r-sa a η| ≤ η^3*(2*h₁) ∧ l/2*η^3 ≤ r-s ∧ r-s ≤ 2*h₁*η^3 := by
  have h₀ := mul_le_mul_of_nonneg_left hz.1 (pow_pos he 3).le
  have h₂ := mul_le_mul_of_nonneg_left hz.2 (pow_pos he 3).le
  have h₃ := abs_le.mp hp
  have h₄ := abs_le.mp hr
  have h₅ := mul_pos (mul_pos hM (eps_pos he)) (zero_lt_one.trans_le hl)
  have h₆ := (abs_nonneg _).trans hr
  rw [abs_le]
  constructor <;> constructor <;>
    linarith only [hk,h₀,h₂,h₃.1,h₃.2,h₄.1,h₄.2,h₅,h₆]


theorem bulk_law (ha : a.Valid) (hb : b.Valid a h₁) (hl : Lattice a b.g₀)
    (hr : Ranges a χ₀ h₁ ρ₀) (hd : DistributionBounds a h₁ ρ₀)
    (hp : PeakLaw a χ₀ ρ) (hf : RefinedBulk a b χ₀ h₁ ρ₀ .mixed)
    (hρ : ρ ∈ Ioc 0 ρ₀) : BulkLaw a χ₀ h₁ ρ := by
  have hh := hr.2.1
  have hq := Clock.quantileBounds ha hl hh
    (by linarith [hb.2.1,hb.2.2.1]) hd hρ
  obtain ⟨l,z,hl',hz,h₀⟩ := hq.1
  obtain ⟨M,hM,h₂⟩ := hp
  obtain ⟨K,_,hK,_,h₃⟩ := hf _ hρ
  obtain ⟨B,hB,h₄⟩ := offset a χ₀
  let C := B+2*K
  have hC : 0 < C := by unfold C; positivity
  refine ⟨hq,l/2,max C (2*h₁),half_pos hl',lt_max_of_lt_left hC,fun δ hδ => ?_⟩
  filter_upwards [eta_small,h₀,h₂ 1 zero_lt_one,h₃ 1 zero_lt_one,h₄,
    log_scale (C+M) (half_pos hl'),near_limit hl.2.1 (2*h₁) hδ]
    with η he hg hh' hv hw hk hlim χ hc u hu
  obtain ⟨s,hs,hs',_⟩ := hh' _ hc _ hu
  obtain ⟨F,hF⟩ := (Carrier.boundedPair ha η χ).1.exists
  obtain ⟨H,r,_,_,ht,hH,h₅,_⟩ := hv _ hc _ hu _ hF
  have h₆ := rms_dist he.1 he.2.2.1 h₅ hH (hw _ hc)
  have h₇ := (hg.1.1)
  obtain ⟨h₈,h₉,h₁₀⟩ := separation he.1 he.2.2.1 hM
    ⟨h₇,hg.1.2.trans hz.le⟩ hk hs' h₆
  exact ⟨s,r,hs,ht,h₆.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left C _) (eps_pos he.1).le) (zero_le_one.trans he.2.2.1)),
    hlim _ h₈,h₉,h₁₀.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (pow_pos he.1 3).le)⟩

theorem leading (ha : a.Valid) (hb : b.Valid a h₁) (hl : Lattice a b.g₀)
    (hr : Ranges a χ₀ h₁ ρ₀) (hd : DistributionBounds a h₁ ρ₀)
    (hn : NonlinearFlow a χ₀) (hq : Quiet a χ₀) (hc : Core a b χ₀ h₁ .mixed)
    (hs : SignalBounds a b χ₀ d) (hp : RefinedPeak a b χ₀ .mixed)
    (hf : RefinedBulk a b χ₀ h₁ ρ₀ .mixed) :
    LeadingLaws a χ₀ h₁ ρ₀ := by
  have hx := fun ρ (hρ : ρ ∈ Ioc 0 (√a.p)) => peak_law ha hl.2.1 hs hp hq hρ
  exact ⟨hr,hl.2.1,hn,hx,hd,nominal_law ha hb hl hr hq hc,fun ρ hρ =>
    bulk_law ha hb hl hr hd (hx _ ⟨hρ.1,hρ.2.trans hr.2.2.2.1.le⟩) hf hρ⟩

end Invert
end DelayedHopf
