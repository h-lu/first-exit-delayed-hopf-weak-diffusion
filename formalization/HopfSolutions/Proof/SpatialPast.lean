module

public import HopfSolutions.Proof.SpatialCancellation

/-! Squared energy to second order at every pre-vertex point. -/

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

def discrepancy (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (F : Waves)
    (h : ℝ) (X : Space) := (‖u (stamp a η χ h) X‖^2)-(corrected a b η χ u Extraction.mixed F h X)-η*(exterior a η h (cross a η χ F h)) X

def pastCost (a : Data) (K : ℝ) := (K+4*√a.M)*K

lemma pre_power (he : η ∈ Ioc 0 1) (hk : 0 < K)
    (hb : BoundedPair a η χ) (hf : CarrierPair a η χ F)
    (hs : (stamp a η χ) h ∈ Icc (entry a b η) (finish a b η))
    (hw : Before a b η χ u K) (hx : (Peak.Past a b η χ X) ((stamp a η χ) h)) :
    |(‖u (stamp a η χ h) X‖^2)-η*((wavePower a η χ F) h X+(cross a η χ F h) X)| ≤ pastCost a K*η^2 := by
  have h₀ := past_bound he hb hk.le hw hs hx
  have h₁' : ‖√η • (Peak.sum a η F (time a η χ h)) X‖ ≤ 2*√a.M*√η := by
    rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_comm]
    exact mul_le_mul_of_nonneg_right (sum_size hb hf ..) (Real.sqrt_nonneg _)
  have h₂ : ‖√η • (Peak.sum a η F (time a η χ h)) X‖^2 = η*((wavePower a η χ F) h X+(cross a η χ F h) X) := by
    rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt he.1.le,sum_power]
  rw [← h₂]
  have h₃ := hw F hf _ hs X hx
  have h₄ : η^(3/2:ℝ) = √η*η := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add_one he.1.ne']
    norm_num
  apply (Saturate.power_diff ..).trans
  apply (mul_le_mul (add_le_add h₀ h₁') h₃ (norm_nonneg _) (by positivity)).trans_eq
  rw [h₄,pastCost]
  linear_combination (K+4*√a.M)*K*η * Real.sq_sqrt he.1.le

lemma correction_before (ha : a.Valid) (he : η ∈ Ioc 0 1)
    (ht : η*(2*a.M) ≤ (plateau a η)/2) (hb : BoundedPair a η χ) (hf : CarrierPair a η χ F)
    (hH : 0 < H) (hw : (profile a b η χ u Extraction.mixed) h X ≤ H*η^(16/3:ℝ)) :
    |(corrected a b η χ u Extraction.mixed F h X)-η*(wavePower a η χ F) h X| ≤ H*η^2 := by
  have hp := ha.plateau_pos he.1
  have h₀ := factor_range hp he.1 ht hb hf h X
  have h₁' := (Logistic.mem hp b χ u .mixed h X).1
  have hh := Real.rpow_le_rpow_of_exponent_ge he.1 he.2 (by norm_num : (2:ℝ) ≤ 16/3)
  rw [Real.rpow_two] at hh
  have hq : (corrected a b η χ u Extraction.mixed F h X)-η*(wavePower a η χ F) h X = (1-η*(wavePower a η χ F) h X/(plateau a η))*(profile a b η χ u Extraction.mixed) h X := by rw [load_eq]; ring
  rw [hq,abs_of_nonneg (mul_nonneg (by linarith [h₀.1]) h₁')]
  exact (mul_le_of_le_one_left h₁' h₀.2).trans
    (hw.trans (mul_le_mul_of_nonneg_left hh hH.le))


lemma outside_past (ha : a.Valid) (hb : b.Valid a h₁) (he : 0 < η) (hl : 1 ≤ L η)
    (hh : h ≤ h₁) (hx : (Peak.Past a b η χ X) ((stamp a η χ) h)) : X ∉ sublevel a η h := by
  intro hy
  have hz := hx (Clock.sublevel_mono a η
    (show h ≤ b.g₀ by linarith [hb.2.1,hb.2.2.1]) hy)
  rw [start_height ha he] at hz
  have hh' := (stamp_order he a χ).le_iff_le.mp hz
  linarith only [hh',((Clock.sublevel_iff ..).mp hy).2,(offset_range ha hb zero_lt_one he hl).1]

lemma discrepancy_before (ha : a.Valid) (hv : b.Valid a h₁) (he : η ∈ Ioc 0 1)
    (hl : 1 ≤ L η) (ht : η*(2*a.M) ≤ (plateau a η)/2) (hk : 0 < K) (hH : 0 < H)
    (hb : BoundedPair a η χ) (hf : CarrierPair a η χ F) (hh : h ≤ h₁)
    (hs : (stamp a η χ) h ∈ Icc (entry a b η) (finish a b η))
    (hw : Before a b η χ u K) (hx : (Peak.Past a b η χ X) ((stamp a η χ) h))
    (hp : ∀ X ∈ (sublevel a η b.g₀), (stamp a η χ) h ≤ (fromVertex a b η χ X) 0 → (profile a b η χ u Extraction.mixed) h X ≤ H*η^(16/3:ℝ)) :
    |(discrepancy a b η χ u F h) X| ≤ (pastCost a K+H)*η^2 := by
  have hz : (profile a b η χ u Extraction.mixed) h X ≤ H*η^(16/3:ℝ) := by
    by_cases hy : X ∈ (sublevel a η b.g₀)
    · exact hp X hy (hx hy)
    rw [Logistic.outside hy]
    exact mul_nonneg hH.le (Real.rpow_pos_of_pos he.1 _).le
  have h₀ := pre_power he hk hb hf hs hw hx
  have h₂ := correction_before ha he ht hb hf hH hz
  rw [discrepancy,outside (outside_past ha hv he.1 hl hh hx),add_mul]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h₀).1,(abs_le.mp h₂).2],
    by linarith only [(abs_le.mp h₀).2,(abs_le.mp h₂).1]⟩

end Spatial
end DelayedHopf
