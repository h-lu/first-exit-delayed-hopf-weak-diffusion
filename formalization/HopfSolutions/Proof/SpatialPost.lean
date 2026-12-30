module

public import HopfSolutions.Proof.SpatialPast

/-! Three error bounds in the interior, transition strip and deleted region. -/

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

def deepCost (a : Data) (K : ℝ) := K/a.p*(2*a.M)

lemma correction_deep (ha : a.Valid) (he : η ∈ Ioc 0 1) (hk : 0 < K)
    (hb : BoundedPair a η χ) (hf : CarrierPair a η χ F)
    (hw : |(plateau a η)-(profile a b η χ u Extraction.mixed) h X| ≤ K*η^2) :
    |(corrected a b η χ u Extraction.mixed F h X)-(profile a b η χ u Extraction.mixed) h X| ≤ deepCost a K*η^2 := by
  have hp := ha.plateau_pos he.1
  have hη := he.1
  have hm := ha.M_pos
  have hh := balance hp (Logistic.mem hp b χ u .mixed h X)
  have h₀ : 1-(profile a b η χ u Extraction.mixed) h X/(plateau a η) ≤ K*η^2/a.p := by
    rw [← div_self hp.ne',← sub_div]
    exact (div_le_div_of_nonneg_right (abs_le.mp hw).2 hp.le).trans
      (div_le_div_of_nonneg_left (by positivity) ha.p_pos (ha.plateau_gt he.1).le)
  rw [abs_of_nonneg (correction he.1 hp hb hf b u .mixed h X).1,load_eq,add_sub_cancel_left]
  exact (mul_le_mul ((mul_le_of_le_one_left hh.1 he.2).trans h₀)
    (wave_range hb hf h X).2 (wave_range hb hf h X).1
      (div_nonneg (by positivity) ha.p_pos.le)).trans_eq (by unfold deepCost; ring)

lemma discrepancy_deep (ha : a.Valid) (he : η ∈ Ioc 0 1) (hk : 0 < K)
    (hb : BoundedPair a η χ) (hf : CarrierPair a η χ F)
    (hd : X ∈ sublevel a η h) (hw : |(plateau a η)-(profile a b η χ u Extraction.mixed) h X| ≤ K*η^2)
    (hu : |(‖u (stamp a η χ h) X‖^2)-(profile a b η χ u Extraction.mixed) h X| ≤ ε*((sensitivity a b η χ u) h X+η)) :
    |(discrepancy a b η χ u F h) X| ≤ ε*(sensitivity a b η χ u) h X+(ε*η+deepCost a K*η^2) := by
  rw [discrepancy,inside hd,mul_zero,sub_zero,← add_assoc,← mul_add]
  have hh := correction_deep ha he hk hb hf hw
  rw [abs_sub_comm] at hh
  exact (abs_sub_le ..).trans (add_le_add hu hh)

lemma shift_le (ha : a.Valid) (he : 0 < η) (hb : BoundedPair a η χ)
    (hf : CarrierPair a η χ F) (h X) :
    |η*(exterior a η h (cross a η χ F h)) X| ≤ 4*a.M*η := by
  rw [abs_mul,abs_of_pos he,mul_comm]
  exact mul_le_mul_of_nonneg_right ((exterior_abs ..).trans (cross_le ha hb hf h X)) he.le

lemma discrepancy_strip (ha : a.Valid) (he : 0 < η)
    (hb : BoundedPair a η χ) (hf : CarrierPair a η χ F)
    (hu : |(‖u (stamp a η χ h) X‖^2)-(profile a b η χ u Extraction.mixed) h X| ≤ ε*(sensitivity a b η χ u) h X+M*η) :
    |(discrepancy a b η χ u F h) X| ≤ ε*(sensitivity a b η χ u) h X+(M+6*a.M)*η := by
  have hh := correction he (ha.plateau_pos he) hb hf b u .mixed h X
  have hg := shift_le ha he hb hf h X
  rw [discrepancy]
  exact abs_le.mpr ⟨by linarith only [hh.2,(abs_le.mp hu).1,(abs_le.mp hg).2],
    by linarith only [hh.1,(abs_le.mp hu).2,(abs_le.mp hg).1,mul_pos ha.M_pos he]⟩

lemma discrepancy_deleted (ha : a.Valid) (he : η ∈ Ioc 0 1) (hp : (plateau a η) ≤ 2)
    (hb : BoundedPair a η χ) (hf : CarrierPair a η χ F) (hu : ‖u ((stamp a η χ) h)‖ ≤ B) (X) :
    |(discrepancy a b η χ u F h) X| ≤ B^2+2+6*a.M := by
  have hw := Logistic.mem (ha.plateau_pos he.1) b χ u .mixed h X
  have hh := correction he.1 (ha.plateau_pos he.1) hb hf b u .mixed h X
  have hg := shift_le ha he.1 hb hf h X
  have ht := pow_le_pow_left₀ (norm_nonneg _) (((u ((stamp a η χ) h)).norm_coe_le_norm X).trans hu) 2
  rw [discrepancy]
  apply abs_le.mpr
  constructor <;> linarith only [ht,hh.1,hh.2,hw.1,hw.2,hp,(abs_le.mp hg).1,(abs_le.mp hg).2,
    sq_nonneg B,sq_nonneg ‖u ((stamp a η χ) h) X‖,ha.M_pos,mul_le_of_le_one_right ha.M_pos.le he.2]

end Spatial
end DelayedHopf
