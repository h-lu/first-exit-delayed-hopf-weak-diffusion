module

public import HopfSolutions.Proof.InvertDistance

/-! Root uniqueness on the whole closed interval and a first hitting height for the true energy. -/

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

lemma root (hl : r ∈ Ioo 0 (h₁/2))
    (hc : ∀ h ∈ Icc 0 h₁, Control a b η χ u F e K ε h)
    (hs : StrictMonoOn (mass a b η χ u e F) (Icc r h₁))
    (hx : ∀ h ∈ Icc 0 r, (mass a b η χ u e F) h < ρ^2) (hy : ρ^2 < (mass a b η χ u e F) (h₁/2)) :
    ∃ H, MassRoot a b η χ u e F h₁ ρ H ∧ H ∈ Ioo r (h₁/2) := by
  have h₀ := hl.1.trans hl.2
  have hh : h₁/2 ≤ h₁ := by linarith
  have ht : ContinuousOn (mass a b η χ u e F) (Icc r (h₁/2)) := fun h hv =>
    (hc h ⟨hl.1.le.trans hv.1,hv.2.trans hh⟩).diff.continuousAt.continuousWithinAt
  have hn := hx r (right_mem_Icc.mpr hl.1.le)
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc hl.2.le ht
    (show ρ^2 ∈ Icc _ _ from ⟨hn.le,hy.le⟩)
  have hg : z ∈ Icc r h₁ := ⟨hz.1,hz.2.trans hh⟩
  refine ⟨z,⟨fun h ht' => (hc h ht').int,⟨hl.1.le.trans hz.1,hg.2⟩,he,?_⟩,
    lt_of_le_of_ne hz.1 (fun h => hn.ne (h.symm ▸ he)),
    lt_of_le_of_ne hz.2 (fun h => hy.ne (h ▸ he.symm))⟩
  intro t ht' ht₀
  rcases le_total t r with h|h
  · exact ((hx _ ⟨ht'.1,h⟩).ne ht₀).elim
  exact hs.injOn ⟨h,ht'.2⟩ hg (ht₀.trans he.symm)

lemma first (ha : a.Valid) (he : 0 < η) (hu : ContinuousOn u a.window)
    (hr : 0 < ρ) (ht : 0 < r ∧ r ≤ h₁/2) (hx : 0 ≤ (stamp a η χ) r) (hy : (stamp a η χ) (h₁/2) ∈ a.window)
    (hq : ∀ s ∈ Icc (-a.T) ((stamp a η χ) r), energy u s < ρ^2)
    (hv : ρ^2 < energy u ((stamp a η χ) (h₁/2))) :
    ∃ x ∈ Ioo r h₁, First a .rms u ρ ((stamp a η χ) x) ∧ energy u ((stamp a η χ) x) = ρ^2 := by
  have hm := stamp_order he a χ
  have hl : ∀ s ∈ Icc 0 ((stamp a η χ) r), observe .rms u s < ρ := fun s hs =>
    (Real.sqrt_lt' hr).mpr (hq s ⟨ha.zero_mem.1.trans hs.1,hs.2⟩)
  have hh : ρ ≤ observe .rms u ((stamp a η χ) (h₁/2)) :=
    (Real.sqrt_sq hr.le).symm.le.trans (Real.sqrt_le_sqrt hv.le)
  obtain ⟨s,hs,hx',hy'⟩ := First.bracket ha hu hx (hm.monotone ht.2) hy hl hh
  obtain ⟨y,rfl⟩ := stamp_surj he a χ s
  have heq := hs.2.2.2.1
  rw [observe] at heq
  refine ⟨y,⟨hm.lt_iff_lt.mp hx',?_⟩,hs,?_⟩
  · have hx₁ := hm.le_iff_le.mp hy'
    have h₁' := hm.lt_iff_lt.mp hx'
    linarith [ht.1]
  rw [← heq]
  exact (Real.sq_sqrt (show 0 ≤ energy u (stamp a η χ y) from
    integral_nonneg fun _ => sq_nonneg _)).symm

end Invert
end DelayedHopf
