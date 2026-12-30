module

public import HopfSolutions.Proof.SpatialMajor

/-! Comparison of the genuine energy with the full corrected mass, with independent tolerances. -/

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

lemma total {q z : ℝ} (he : 0 < η) (hε : ε ≤ δ) (hr : ε ≤ r/4)
    (hk : K*η < r/4) (hm : 0 < M) (hx : x ≤ r/4/M) (hq : 0 ≤ q) (D : ℝ) :
    ε*q+(ε*η+K*η^2)+M*η*x+D*z+r/4*η ≤ δ*q+r*η+D/(2*π)*(2*π*z) := by
  have hh := (le_div_iff₀' hm).mp hx
  rw [show D/(2*π)*(2*π*z) = D*z by field_simp]
  linarith only [mul_le_mul_of_nonneg_right hε hq,mul_le_mul_of_nonneg_right hr he.le,
    mul_le_mul_of_nonneg_right hk.le he.le,mul_le_mul_of_nonneg_right hh he.le]

theorem integral (ha : a.Valid) (hb : b.Valid a h₁) (hl : Lattice a b.g₀)
    (hn : NonlinearFlow a χ₀) (hw : RealWaves a b χ₀) (hp : PeakWindow a b χ₀)
    (hr : Uniform a χ₀ (Readable a b)) (hg : Partition a b χ₀ h₁ J) :
    IntegralComparison a b χ₀ h₁ J := by
  obtain ⟨B,hB,h₀⟩ := hn
  obtain ⟨k,hk,h₂⟩ := before hb hw
  obtain ⟨H,hH,h₃⟩ := hp.1
  obtain ⟨C,K,hC,hK,h₄⟩ := hg
  have hm := ha.M_pos
  refine ⟨lossAll a B/(2*π),by unfold lossAll; positivity,fun δ hd r hr' => ?_⟩
  let ε := min δ (r/4)
  have hε : 0 < ε := by unfold ε; positivity
  have hq : 0 < r/4 := by positivity
  obtain ⟨M,hM,h₅⟩ := h₄ ε hε
  have hy : 0 < M+6*a.M := by positivity
  filter_upwards [eta_small,h₀,h₂,h₃,h₅,hr,placement ha hb hl.2.1 χ₀,thin ha,
    (Logistic.plateau_tendsto a).eventually_le_const (ha.p_lt_one.trans_le one_le_two),
    scale (priceAll a k H K) hq,strip_small hl C (div_pos hq hy),
    cancellation ha hb hl χ₀ _ hq] with η he hn' hw' hp' hg' hr₀ hw₀ ht hP hk' hS hc χ hχ u hu F hf h hh
  have hη := he.1
  have hT := stamp_mem hη hb (hw₀ _ hχ) hh
  have hW := (hw₀ _ hχ).contains ha hT.1 hT.2
  have hU := (hn' _ hχ).2 _ hu _ hW
  have hA := Carrier.boundedPair ha η χ
  have hR := hr₀ _ hχ _ hu
  have hi := hR.integrable (ha.plateau_pos hη) hη hA hf .mixed h
  have hD : Integrable ((sensitivity a b η χ u) h) dx := hR.integrable_response (ha.plateau_pos hη) .mixed h
  have hj := combine ha hb ⟨hη,he.2.1⟩ he.2.2.1 hP ht hk hH hC hK hε hM
    hA hf hh.2 hT (hw' _ hχ _ hu) hU (hp' _ hχ _ hu h).2 (hg' _ hχ _ hu)
  obtain ⟨hi',heq⟩ := major ha hD (Factor.omitted_meas (J η χ u) η) C ε
    (priceAll a k H K) (M+6*a.M) (lossAll a B)
  have h₆ := restore ha hη hf hi (hc _ hχ _ hf _ hh) hi' hj
  rw [heq] at h₆
  have h₇ : 0 ≤ ∫ X, (sensitivity a b η χ u) h X ∂dx := integral_nonneg fun X =>
    (Logistic.sensitivity_mem (ha.plateau_pos hη) b χ u h X).1
  exact ⟨hW,hi,hD,h₆.trans (total hη (min_le_left ..) (min_le_right ..) hk' hy
    (hS h ⟨hh.1,by linarith [hb.2.1,hb.2.2.1,hh.2]⟩) h₇ _)⟩

end Spatial
end DelayedHopf
