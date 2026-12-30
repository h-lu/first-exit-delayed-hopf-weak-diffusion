module

public import HopfSolutions.Proof.SpatialDifferential

/-! Pointwise bounds for differentiation at any height. -/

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

lemma thin (ha : a.Valid) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), η*(2*a.M) ≤ plateau a η/2 := by
  have ht := (eta_tendsto.mul_const (2*a.M)).eventually_le_const
    (show 0*(2*a.M) < a.p/2 by rw [zero_mul]; exact half_pos ha.p_pos)
  filter_upwards [eta_small,ht] with η he hh
  linarith only [ha.plateau_gt he.1,hh]

lemma factor_range (hp : 0 < (plateau a η)) (he : 0 < η) (ht : η*(2*a.M) ≤ (plateau a η)/2)
    (hb : BoundedPair a η χ) (hf : CarrierPair a η χ F) (h X) :
    1-η*(wavePower a η χ F) h X/(plateau a η) ∈ Icc (1/2:ℝ) 1 := by
  have hs := wave_range hb hf h X
  have hl := (mul_le_mul_of_nonneg_left hs.2 he.le).trans ht
  have h₀ : η*(wavePower a η χ F) h X/(plateau a η) ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith)
  exact ⟨by linarith only [h₀],sub_le_self _ (div_nonneg (mul_nonneg he.le hs.1) hp.le)⟩

lemma main_bounds (hp : 0 < (plateau a η)) (he : 0 < η) (ht : η*(2*a.M) ≤ (plateau a η)/2)
    (hb : BoundedPair a η χ) (hf : CarrierPair a η χ F) (b u e h X) :
    (mainTerm a b η χ u e F) h X ∈ Icc ((1/2)*(response a b η χ u e) h X) ((response a b η χ u e) h X) := by
  have hw := response_range hp b χ u e h X
  have hg := factor_range hp he ht hb hf h X
  exact ⟨mul_le_mul_of_nonneg_right hg.1 hw.1,mul_le_of_le_one_left hw.1 hg.2⟩

lemma residual_bound (hp : 0 < (plateau a η)) (he : 0 < η)
    (hb : BoundedPair a η χ) (hf : CarrierPair a η χ F) (b u e h X) :
    |(residual a b η χ u e F) h X| ≤ η*(16*a.M^2) := by
  have hw := balance hp (Logistic.mem hp b χ u e h X)
  rw [residual,abs_mul,abs_of_nonneg (mul_nonneg he.le hw.1)]
  exact mul_le_mul (mul_le_of_le_one_right he.le hw.2) (gradient_bound hb hf h X)
    (abs_nonneg _) he.le

lemma dominator (ha : a.Valid) (he : 0 < η) (ht : η*(2*a.M) ≤ (plateau a η)/2)
    (hb : BoundedPair a η χ) (hf : CarrierPair a η χ F) (b u e h X) :
    ‖(differential a b η χ u e F) h X‖ ≤ 2*a.p/η*(plateau a η)+η*(16*a.M^2) := by
  have hp := ha.plateau_pos he
  have hw := response_range hp b χ u e h X
  have hg := main_bounds hp he ht hb hf b u e h X
  have hh := (mul_nonneg (by norm_num) hw.1).trans hg.1
  have hc := div_pos (mul_pos zero_lt_two ha.p_pos) he
  rw [Real.norm_eq_abs]
  apply (abs_add_le ..).trans
  rw [abs_of_nonneg (mul_nonneg hc.le hh)]
  exact add_le_add (mul_le_mul_of_nonneg_left (hg.2.trans hw.2) hc.le)
    (residual_bound hp he hb hf b u e h X)

end Spatial
end DelayedHopf
