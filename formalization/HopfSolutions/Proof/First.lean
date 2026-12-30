module

public import HopfSolutions.Proof.Observables

/-! First contact for continuous observations on a finite window, including the WithTop-valued hitting time. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf


variable {a : Data} {j : Observer} {u : Trajectory} {ρ s t : ℝ}

lemma First.make (hs : 0 ≤ s) (hw : s ∈ a.window)
    (he : observe j u s = ρ) (hb : ∀ r ∈ Ico 0 s, observe j u r < ρ) :
    First a j u ρ s := by
  refine ⟨hs,hw,?_,he,hb⟩
  unfold hitTime
  apply le_antisymm (hittingAfter_le_of_mem hs (mem_singleton_iff.mpr he))
  apply le_of_not_gt
  rw [hittingAfter_lt_iff]
  rintro ⟨r,hr,h⟩
  exact (hb r hr).ne (mem_singleton_iff.mp h)

lemma First.unique (hs : First a j u ρ s) (ht : First a j u ρ t) : s = t :=
  WithTop.coe_injective (hs.2.2.1.symm.trans ht.2.2.1)

lemma First.bracket (ha : a.Valid) (hc : ContinuousOn u a.window)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ∈ a.window)
    (hb : ∀ r ∈ Icc 0 x, observe j u r < ρ) (he : ρ ≤ observe j u y) :
    ∃ s, First a j u ρ s ∧ x < s ∧ s ≤ y := by
  have hw : Icc 0 y ⊆ a.window := Icc_subset_Icc ha.zero_mem.1 hy.2
  have h := (observe_continuous j hc).mono hw
  have hk := h.upperSemicontinuousOn.isCompact_inter_preimage_Ici isCompact_Icc ρ
  obtain ⟨s,hs⟩ := hk.exists_isLeast ⟨y,⟨hx.trans hxy,le_rfl⟩,he⟩
  have hs' : s ∈ Icc 0 y := hs.1.1
  have hρ : ρ ≤ observe j u s := hs.1.2
  have hxs : x < s := lt_of_not_ge fun hu => (hb s ⟨hs'.1,hu⟩).not_ge hρ
  have hpre : ∀ r ∈ Ico 0 s, observe j u r < ρ := by
    intro r hr
    exact lt_of_not_ge fun hh => hr.2.not_ge (hs.2 ⟨⟨hr.1, hr.2.le.trans hs'.2⟩,hh⟩)
  have hhit : observe j u s = ρ := by
    have h0 := hb 0 ⟨le_rfl,hx⟩
    obtain ⟨r,hr,hr'⟩ := intermediate_value_Icc hs'.1
      (h.mono (Icc_subset_Icc le_rfl hs'.2)) (show ρ ∈ Icc _ _ from ⟨h0.le,hρ⟩)
    have heq : s = r := le_antisymm (hs.2 ⟨⟨hr.1,hr.2.trans hs'.2⟩,hr'.ge⟩) hr.2
    exact heq.symm ▸ hr'
  exact ⟨s,First.make hs'.1 (hw hs') hhit hpre,hxs,hs'.2⟩

end DelayedHopf
