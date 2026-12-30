module

public import HopfSolutions.Proof.InvertMatching

/-! Inverting the quantitative distribution bounds at the corrected level. -/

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

def Gain (a : Data) (η h₁ c : ℝ) :=
  ∀ x ∈ Icc 0 h₁, ∀ y ∈ Icc x h₁, c*(y-x) ≤ cdf a η y-cdf a η x

lemma Gain.dist (hg : Gain a η h₁ c) (ha : a.Valid) (he : 0 < η) (hk : 0 < K)
    (hc : 0 < c) (hx : x ∈ Icc 0 h₁) (hy : y ∈ Icc 0 h₁)
    (hd : a.p*cdf a η x ≤ a.p*cdf a η y+K*η) :
    x-y ≤ K/(a.p*c)*η := by
  have hp := ha.p_pos
  rcases le_total x y with h|h
  · exact (sub_nonpos.mpr h).trans (by positivity)
  have hh := mul_le_mul_of_nonneg_left (hg _ hy _ ⟨h,hx.2⟩) hp.le
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [hh,hd]

lemma quantile (ha : a.Valid) (he : 0 < η) (hl : 1 ≤ L η)
    (hK : 0 < K) (hC : 0 < C) (hc : 0 < c)
    (hcut : cut C η ≤ min r (h₁/2)) (hH : H ∈ Ioo r (h₁/2))
    (hq : (delay a ρ η) ∈ Icc 0 h₁) (hw : cdf a η (delay a ρ η) = ρ^2/a.p)
    (hg : Gain a η h₁ c) (hx : Envelope a b η χ u F H C K)
    (hy : (mass a b η χ u Extraction.mixed F) H = ρ^2) :
    |H-(delay a ρ η)| ≤ (C+K/(a.p*c))*η*L η := by
  have hp := ha.p_pos
  have h₀ : 0 < cut C η := by
    have h := zero_lt_one.trans_le hl
    unfold cut
    positivity
  obtain ⟨h₂,h₃⟩ := le_min_iff.mp hcut
  have h₄ : H-cut C η ∈ Icc (0:ℝ) h₁ := ⟨by linarith [hH.1],by linarith [hH.2]⟩
  have h₅ : H+cut C η ∈ Icc (0:ℝ) h₁ := ⟨by linarith [hH.1],by linarith [hH.2]⟩
  have hh : a.p*cdf a η (delay a ρ η) = ρ^2 := by rw [hw,mul_div_cancel₀ _ hp.ne']
  have h₆ := hg.dist ha he hK hc h₄ hq (by linarith only [hh,hx.1,hy])
  have h₇ := hg.dist ha he hK hc hq h₅ (by linarith only [hh,hx.2,hy])
  have hz := le_mul_of_one_le_right (show 0 ≤ K/(a.p*c)*η by positivity) hl
  unfold cut at h₆ h₇
  exact abs_le.mpr ⟨by linarith only [h₇,hz],by linarith only [h₆,hz]⟩

end Invert
end DelayedHopf
