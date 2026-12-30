module

public import HopfSolutions.Proof.InvertMixed

/-! Recovering the distribution at the nominal times, including the left endpoint. -/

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

lemma drift_nn (ha : a.Valid) (he : 0 < η) (hl : 1 ≤ L η) (hc : |χ| ≤ a.p) :
    0 ≤ drift a η χ := by
  have hp := ha.p_pos
  have ht := ha.p_lt_one
  have hg : gammaShift a χ ≤ 1 := by
    rw [gammaShift,div_le_iff₀ (by positivity)]
    linarith only [ht,(abs_le.mp hc).1,mul_nonneg hp.le (sq_nonneg χ),sq_nonneg a.p]
  have hy : a.p*3 ≤ 8 := by linarith
  have h₀ : 1 ≤ 8/(3*a.p) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  exact mul_nonneg (mul_nonneg he.le (sub_nonneg.mpr (hg.trans h₀))) (zero_le_one.trans hl)

lemma nominal (a η χ h) :
    sa a η+η^3*h = (stamp a η χ) (h-drift a η χ) := by
  rw [stamp,sc,drift,eps]
  ring

lemma energy_close (ha : a.Valid) (hc : Core a b χ₀ h₁ .mixed) (hd : 0 < δ) :
    Uniform a χ₀ fun η χ u => ∀ h ∈ Icc 0 h₁, (stamp a η χ) h ∈ a.window ∧
      |energy u ((stamp a η χ) h)-a.p*cdf a η h| ≤ δ := by
  obtain ⟨K,hK,hh⟩ := hc
  have h₀ : 0 < δ/5 := by positivity
  filter_upwards [eta_small,hh _ h₀,scale K h₀,
    (Logistic.plateau_tendsto a).eventually_le_const (ha.p_lt_one.trans_le one_le_two)]
    with η he h hh' hp χ hc u hu t ht
  obtain ⟨F,hF⟩ := (Carrier.boundedPair ha η χ).1.exists
  have hx := h _ hc _ hu _ hF t ht
  exact ⟨hx.mem,(hx.cdf_dist ha ⟨he.1,he.2.1⟩ hp hK h₀ hh'.le).trans_eq (by ring)⟩

theorem nominal_law (ha : a.Valid) (hb : b.Valid a h₁) (hl : Lattice a b.g₀)
    (hr : Ranges a χ₀ h₁ ρ₀) (hq : Quiet a χ₀) (hg : Core a b χ₀ h₁ .mixed) :
    DistributionLaw a χ₀ h₁ := by
  intro δ hd
  obtain ⟨r,h₀,h₁'⟩ := hq _ (half_pos hd)
  obtain ⟨R,hR,h₂⟩ := scaled_cdf ha hl (half_pos hd)
  obtain ⟨_,_,h₃⟩ := hl.2.1
  filter_upwards [h₁',h₂,h₃,eta_small,drift_zero a χ₀ (lt_min hR (half_pos hb.1)),
    placement ha hb hl.2.1 χ₀,energy_close ha hg (half_pos hd)]
    with η hx hy ht he h₄ h₅ h₆ χ hc u hu y hh
  have hn := drift_nn ha he.1 he.2.2.1
    (sub_pos.mp (hr.2.2.2.2 χ hc).1).le
  obtain ⟨h₇,h₈⟩ := le_min_iff.mp (h₄ _ hc)
  let z := y-drift a η χ
  have hz : |z-y| ≤ R := by unfold z; rwa [sub_right_comm,sub_self,zero_sub,abs_neg]
  have hy' := hy y ⟨hh.1,by linarith [hh.2,hb.2.1,hb.2.2.1]⟩ z hz
  have hz₁ : z ≤ h₁ := (sub_le_self _ hn).trans hh.2
  rw [nominal]
  have hz₂ : stamp a η χ z ∈ a.window ∧ |energy u (stamp a η χ z)-a.p*cdf a η z| ≤ δ/2 := by
    rcases le_or_gt 0 z with h|h
    · exact h₆ _ hc _ hu z ⟨h,hz₁⟩
    have hw := h₅ _ hc
    have hs := (stamp_order he.1 a χ).monotone
    have hw₁ : entry a b η ≤ stamp a η χ z := hw.start.trans (hs (by
      unfold z
      linarith only [hh.1,(abs_le.mp h₈).2]))
    have hw₂ := (hs (le_trans hz₁ hb.2.2.1.le)).trans hw.stop
    have hw₃ := hw.contains ha hw₁ hw₂
    have hw₄ := hx _ hc _ hu _ ⟨hw₃.1,hs (h.le.trans h₀.le)⟩
    rw [Clock.cdf_neg ht.2.1 h,mul_zero,sub_zero,
      abs_of_nonneg (show 0 ≤ energy u (stamp a η χ z) from integral_nonneg fun _ => sq_nonneg _)]
    exact ⟨hw₃,hw₄.le⟩
  exact ⟨hz₂.1,(abs_sub_le ..).trans_lt ((add_lt_add_of_le_of_lt hz₂.2 hy').trans_eq
    (by ring))⟩

end Invert
end DelayedHopf
