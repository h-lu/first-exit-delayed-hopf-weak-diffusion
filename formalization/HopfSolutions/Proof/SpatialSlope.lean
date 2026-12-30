module

public import HopfSolutions.Proof.SpatialCompare

/-! Transferring the full differential with the same two waves and height. -/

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

def price (a : Data) := 2*a.p+16*a.M^2/a.p

lemma price_pos (ha : a.Valid) : 0 < price a := by
  have hp := ha.p_pos
  unfold price
  positivity

lemma velocity_bound (ha : a.Valid) (he : η ∈ Ioc 0 1)
    (hx : x ∈ Ico 0 (plateau a η)) (hy : y ∈ Ico 0 (plateau a η))
    (hw : w ∈ Icc (1/2:ℝ) 1) (hg : |z| ≤ 16*a.M^2) :
    |2*a.p/η*(w*Logistic.weight (plateau a η) x) + η*(1-x/(plateau a η))*z -
      (2*a.p/η*(w*Logistic.weight (plateau a η) y) + η*(1-y/(plateau a η))*z)| ≤
      price a/η*|x-y| := by
  have h₀ := he.1
  have h₁ := ha.p_pos
  have hp := ha.plateau_pos h₀
  have h₂ := ha.plateau_gt h₀
  have h₃ : η^2*a.p ≤ (plateau a η) :=
    (mul_le_of_le_one_left h₁.le (pow_le_one₀ he.1.le he.2)).trans h₂.le
  have h₄ : η/(plateau a η)*|z| ≤ 16*a.M^2/a.p/η := by
    apply le_trans (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ η/(plateau a η)))
    have ht : η/(plateau a η) ≤ 1/(a.p*η) := by
      rw [div_le_div_iff₀ hp (by positivity)]
      linarith only [h₃]
    exact (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 16*a.M^2)).trans_eq
      (by field_simp)
  rw [add_sub_add_comm,← mul_sub,← mul_sub,← sub_mul,← mul_sub,
    sub_sub_sub_cancel_left,← sub_div,price,add_div,add_mul]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_div (y-x),abs_of_pos hp,abs_sub_comm y x,
    abs_of_pos h₀,abs_of_nonneg (show 0 ≤ w by linarith [hw.1]),
    abs_of_pos (by positivity : 0 < 2*a.p/η)]
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (abs_nonneg _) hw.2).trans (weight_lip hp hx hy))
    (by positivity)) ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right h₄ (abs_nonneg _)))

lemma differential_dist (ha : a.Valid) (he : η ∈ Ioc 0 1) (ht : η*(2*a.M) ≤ (plateau a η)/2)
    (hb : BoundedPair a η χ) (hf : CarrierPair a η χ F) (b u h X) :
    |differential a b η χ u .mixed F h X - differential a b η χ u .forced F h X| ≤
      price a/η*|(profile a b η χ u Extraction.forced) h X-(profile a b η χ u Extraction.mixed) h X| := by
  have hp := ha.plateau_pos he.1
  rw [abs_sub_comm (profile _ _ _ _ _ .forced _ _)]
  exact velocity_bound ha he (Logistic.mem hp b χ u .mixed h X)
    (Logistic.mem hp b χ u .forced h X) (factor_range hp he.1 ht hb hf h X)
    (gradient_bound hb hf h X)

end Spatial
end DelayedHopf
