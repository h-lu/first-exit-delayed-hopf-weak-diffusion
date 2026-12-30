module

public import HopfSolutions.Proof.InvertTransfer

/-! A common set of hypotheses for both spatial inversions. -/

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

def Core (a : Data) (b : Setup) (χ₀ h₁ : ℝ) (e : Extraction) :=
  ∃ K > (0:ℝ), ∀ δ > (0:ℝ), Uniform a χ₀ fun η χ u =>
    ∀ F, CarrierPair a η χ F → ∀ h ∈ Icc 0 h₁,
      Control a b η χ u F e K δ h

lemma shrink (he : 0 < η) (hd : D ∈ Icc (0:ℝ) 2) (hε : 0 < ε)
    (ht : 3*ε ≤ δ) (hg : |z-y| ≤ ε*D)
    (hw : |x-y| ≤ ε*D+ε*η+v) (hx : |y-w| < ε) :
    |x-z| ≤ δ*(D+η)+v ∧ |z-w| ≤ δ := by
  have h₀ := mul_le_mul_of_nonneg_right ht hd.1
  have h₂ := mul_le_mul_of_nonneg_right (show ε ≤ δ by linarith) he.le
  have h₃ := mul_le_mul_of_nonneg_left hd.2 hε.le
  constructor
  · rw [abs_sub_comm] at hg
    exact (abs_sub_le x y z).trans (by linarith only [h₀,h₂,hg,hw,mul_nonneg hε.le hd.1])
  exact (abs_sub_le z y w).trans (by linarith only [ht,h₃,hg,hx])

theorem core (ha : a.Valid) (hm : MassComparison a b χ₀ h₁)
    (hr : Uniform a χ₀ (Readable a b)) (hg : (Allow a b χ₀ h₁ e)) :
    Core a b χ₀ h₁ e := by
  obtain ⟨K,C,hK,_,hh⟩ := hm.1
  refine ⟨K,hK,fun δ hd => ?_⟩
  let ε := min (a.p/2) (δ/3)
  have hε := lt_min (half_pos ha.p_pos) (show 0 < δ/3 by positivity)
  have ht : 3*ε ≤ δ := by linarith only [show ε ≤ δ/3 from min_le_right ..]
  filter_upwards [eta_small,hh ε hε,relate ha hg hr hε,hr,thin ha,
    (Logistic.plateau_tendsto a).eventually_le_const (ha.p_lt_one.trans_le one_le_two)]
    with η he h₀ h₂ h₃ h₄ h₅ χ hc u hu F hf h hy
  obtain ⟨hw,_,hi,hx,hd',_,_,v,hv,hv'⟩ := h₀ _ hc _ hu _ hf h hy
  obtain ⟨hd₁,hd₂⟩ := h₂ _ hc _ hu _ hf h hy
  obtain ⟨w,h₆,h₇⟩ := hd₂ v hv
  have hR := h₃ _ hc _ hu
  have hb := Carrier.boundedPair ha η χ
  have hp := ha.plateau_pos he.1
  have hn := average_nn hp b χ u h
  obtain ⟨h₈,h₉⟩ := shrink he.1 ⟨hn,(average_le hp hi).trans h₅⟩ hε ht hd₁ hx hd'
  have h₁' := predicted ha he.1 h₄ hb hf hR h
  exact ⟨hw,hR.integrable hp he.1 hb hf e h,hi,h₈,h₉,w,h₆,
    lower he.1 hn (min_le_left ..) h₁' hv' h₇⟩

end Invert
end DelayedHopf
