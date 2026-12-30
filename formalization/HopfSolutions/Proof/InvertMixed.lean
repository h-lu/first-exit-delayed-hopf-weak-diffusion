module

public import HopfSolutions.Proof.InvertQuantile

/-! The corrected RMS law for the mixed coefficient, with both errors and a unique root. -/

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

theorem mixed (ha : a.Valid) (hb : b.Valid a h₁) (hh : 0 < h₁) (hl : Lattice a b.g₀)
    (hd : DistributionBounds a h₁ ρ₀) (hf : Distribution a b χ₀ h₁)
    (hm : Matching a b χ₀ h₁ ρ₀ .mixed) : RefinedBulk a b χ₀ h₁ ρ₀ .mixed := by
  intro ρ hρ
  have ht : h₁/2 ≤ 2*b.g₀ := by linarith [hb.2.1,hb.2.2.1]
  obtain ⟨⟨l,z,hl',hz,hq⟩,_⟩ := Clock.quantileBounds ha hl hh ht hd hρ
  obtain ⟨c,hc,hg⟩ := hd
  obtain ⟨C,K,hC,hK,h₀⟩ := hf
  obtain ⟨M,r,hM,hr,h₂⟩ := hm _ hρ
  let A := C+K/(a.p*c)
  refine ⟨max M A,r,lt_max_of_lt_left hM,hr,fun δ hδ => ?_⟩
  filter_upwards [h₂ δ hδ,h₀,hg,hq,eta_small,
    (cut_zero C).eventually_le_const (lt_min hr (half_pos hh))]
    with η hm' hf' hg' hq' he h₃ χ hχ u hu F hF
  obtain ⟨H,s,hH,hH',hs,h₄,h₅⟩ := hm' _ hχ _ hu _ hF
  have hx := hf' _ hχ _ hu _ hF H hH.2.1
  have hy := quantile ha he.1 he.2.2.1 hK hC hc h₃ hH'
    ⟨hl'.le.trans hq'.1.1,hq'.1.2.trans hz.le⟩ hq'.2.2 hg'.2.2 hx hH.2.2.1
  exact ⟨H,s,hH,hH',hs,hy.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_max_right M A) he.1.le) (zero_le_one.trans he.2.2.1)),h₄.trans
      (mul_le_mul_of_nonneg_right (le_max_left M A) (eps_pos he.1).le),h₅⟩

lemma height_dist (he : 0 < η) (hη : 1 ≤ L η)
    (hx : |s-(stamp a η χ) x| ≤ K*eps η) (hy : |s-(stamp a η χ) y| ≤ M*eps η)
    (hz : |y-z| ≤ M*η*L η) :
    |x-z| ≤ (K+M+M)*η*L η := by
  rw [abs_sub_comm] at hx
  have hh := (abs_sub_le ..).trans (add_le_add hx hy)
  rw [stamp,stamp,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos (pow_pos he 3)] at hh
  have hd : |x-y| ≤ (K+M)*η := by
    apply le_of_mul_le_mul_left _ (pow_pos he 3)
    rw [eps] at hh
    linarith only [hh]
  have hv := le_mul_of_one_le_right ((abs_nonneg _).trans hd) hη
  exact (abs_sub_le x y z).trans (by linarith only [hd,hv,hz])


theorem forced (hg : RefinedBulk a b χ₀ h₁ ρ₀ .mixed)
    (hm : Matching a b χ₀ h₁ ρ₀ .forced) : RefinedBulk a b χ₀ h₁ ρ₀ .forced := by
  intro ρ hρ
  obtain ⟨M,_,hM,_,h₀⟩ := hg _ hρ
  obtain ⟨K,r,hK,hr,h₂⟩ := hm _ hρ
  refine ⟨K+M+M,r,by positivity,hr,fun δ hd => ?_⟩
  filter_upwards [h₀ 1 zero_lt_one,h₂ δ hd,eta_small] with η hg' hm' he χ hc u hu F hf
  obtain ⟨y,t,_,_,ht,hy,hz,_⟩ := hg' _ hc _ hu _ hf
  obtain ⟨x,s,hx,hx',hs,hd',h⟩ := hm' _ hc _ hu _ hf
  have hst := First.unique hs ht
  subst t
  exact ⟨x,s,hx,hx',hs,height_dist he.1 he.2.2.1 hd' hz hy,
    hd'.trans (mul_le_mul_of_nonneg_right (by linarith) (eps_pos he.1).le),h⟩

theorem refined (ha : a.Valid) (hb : b.Valid a h₁) (hh : 0 < h₁) (hl : Lattice a b.g₀)
    (hd : DistributionBounds a h₁ ρ₀) (hf : Distribution a b χ₀ h₁)
    (hq : Quiet a χ₀) (hc : MassComparison a b χ₀ h₁)
    (hr : Uniform a χ₀ (Readable a b)) :
    RefinedBulk a b χ₀ h₁ ρ₀ .mixed ∧
    (Replacement a b χ₀ h₁ → RefinedBulk a b χ₀ h₁ ρ₀ .forced) := by
  have amt (e : Extraction) (he : Allow a b χ₀ h₁ e) :=
    matching ha hb hh hl.2.1 hd hq (core ha hc hr he) hc.2
  have hr' := mixed ha hb hh hl hd hf (amt .mixed trivial)
  exact ⟨hr',fun h => forced hr' (amt .forced h)⟩

end Invert
end DelayedHopf
