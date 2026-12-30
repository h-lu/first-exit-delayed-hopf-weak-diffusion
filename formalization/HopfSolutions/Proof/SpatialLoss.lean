module

public import HopfSolutions.Proof.SpatialCDF

/-! Keeping the deleted length until the final substitution of the order bound. -/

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

lemma deletion (ho : OrderWith a b χ₀ d J) :
    ∃ K > (0:ℝ), Uniform a χ₀ fun η χ u =>
      MeasurableSet (omitted η (J η χ u)) ∧ 2*π*dx.real (omitted η (J η χ u)) ≤ (if a.p ∈ exceptional then K*η else 0) := by
  obtain ⟨_,_,K,_,_,_,hK,h⟩ := ho
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with η he χ hc u hu
  obtain ⟨_,_,_,_,hm,hd,h₀⟩ := he _ hc _ hu
  refine ⟨hm,?_⟩
  split_ifs with h₁
  · exact hd
  simp [h₀ h₁]

lemma loss (he : 0 < η) (hb : 0 < B)
    (hd : 2*π*dx.real S ≤ if a.p ∈ exceptional then K*η else 0)
    (hM : B*K ≤ M) :
    B*(2*π*dx.real S) ≤ if a.p ∈ exceptional then M*η else 0 := by
  apply (mul_le_mul_of_nonneg_left hd hb.le).trans
  split_ifs
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hM he.le
  rw [mul_zero]

def Lower (a : Data) (b : Setup) (χ₀ h₁ : ℝ) :=
  ∀ r ∈ Ioo 0 h₁, ∃ k > (0:ℝ), Uniform a χ₀ fun η χ u =>
    ∀ h ∈ Icc r h₁, k*η ≤ ∫ X, sensitivity a b η χ u h X ∂dx

theorem comparison (ha : a.Valid) (hb : b.Valid a h₁) (hl : Lattice a b.g₀)
    (hp : Prepared a b χ₀) (ho : OrderWith a b χ₀ d J)
    (hr : Uniform a χ₀ (Readable a b)) (hf : Distribution a b χ₀ h₁)
    (hi : IntegralComparison a b χ₀ h₁ J) (hd : Lower a b χ₀ h₁) :
    MassComparison a b χ₀ h₁ := by
  obtain ⟨C,K,hC,hK,h₀⟩ := hf
  obtain ⟨B,hB,h₂⟩ := hi
  obtain ⟨R,_,h₃⟩ := deletion ho
  let M := max K (max (B*R) (16*a.M^2))
  have hK' : K ≤ M := le_max_left ..
  have hB' : B*R ≤ M := le_trans (le_max_left ..) (le_max_right ..)
  have hM : 16*a.M^2 ≤ M := le_trans (le_max_right ..) (le_max_right ..)
  refine ⟨⟨M,C,hK.trans_le hK',hC,fun δ hδ => ?_⟩,hd⟩
  filter_upwards [eta_small,h₀,h₂ δ hδ δ hδ,h₃,cdf_close ha hl C K hδ,
    hp.2 b.ball le_rfl,hr,thin ha] with η he h₄ h₅ h₆ h₇ h₈ h₉ ht χ hc u hu F hw y hy
  have henv := h₄ _ hc _ hu _ hw y hy
  have hg := henv.increase he.1 hK'
  have hz := h₇ y ⟨hy.1,by linarith only [hy.2,hb.2.2.1,hl.1]⟩ _ _ _ henv
  have hL := loss he.1 hB (h₆ _ hc _ hu).2 hB'
  obtain ⟨hw',hi',hD,hd'⟩ := h₅ _ hc _ hu _ hw y hy
  obtain ⟨v,hv,hs⟩ := (h₉ _ hc _ hu).mass_deriv ha he.1 ht (h₈ _ hc _ hu).2.1 hw y
  exact ⟨hw',hi',hD,hd'.trans (add_le_add le_rfl hL),hz,hg.1,hg.2,
    v,hv,hs.trans (mul_le_mul_of_nonneg_right hM he.1.le)⟩

end Spatial
end DelayedHopf
