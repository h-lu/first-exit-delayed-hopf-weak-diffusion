module

public import HopfSolutions.Proof.SpatialBounds
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiation under the spatial integral without excluding zero-amplitude points. -/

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

lemma Readable.main (hr : Readable a b η χ u) (hp : 0 < (plateau a η)) (he : 0 < η)
    (ht : η*(2*a.M) ≤ (plateau a η)/2) (hb : BoundedPair a η χ) (hf : CarrierPair a η χ F)
    (e h) : Integrable ((mainTerm a b η χ u e F) h) dx := by
  have hm := hr e h
  have hv : Measurable ((response a b η χ u e) h) := hm.mul (measurable_const.sub (hm.div_const _))
  have hh : Measurable ((mainTerm a b η χ u e F) h) :=
    (measurable_const.sub ((measurable_const.mul (wave_cont hf h).measurable).div_const _)).mul hv
  apply bounded (K := (plateau a η)) hh
  intro X
  have hw := response_range hp b χ u e h X
  have hg := main_bounds hp he ht hb hf b u e h X
  exact ⟨(mul_nonneg (by norm_num) hw.1).trans hg.1,hg.2.trans hw.2⟩

lemma Readable.rest (hr : Readable a b η χ u) (hp : 0 < (plateau a η)) (he : 0 < η)
    (hb : BoundedPair a η χ) (hf : CarrierPair a η χ F) (e h) :
    Integrable ((residual a b η χ u e F) h) dx := by
  have hh : Measurable ((residual a b η χ u e F) h) :=
    (measurable_const.mul (measurable_const.sub ((hr e h).div_const _))).mul
      (gradient_cont hf h).measurable
  apply (integrable_const (η*(16*a.M^2))).mono' hh.aestronglyMeasurable
  exact Eventually.of_forall fun X => by
    rw [Real.norm_eq_abs]
    exact residual_bound hp he hb hf b u e h X

def speed (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory)
    (e : Extraction) (F : Waves) (h : ℝ) := ∫ X, (differential a b η χ u e F) h X ∂dx

lemma Readable.diff (hr : Readable a b η χ u) (ha : a.Valid) (he : 0 < η)
    (ht : η*(2*a.M) ≤ (plateau a η)/2) (hb : BoundedPair a η χ) (hf : CarrierPair a η χ F)
    (e h) : Integrable ((differential a b η χ u e F) h) dx ∧ HasDerivAt (mass a b η χ u e F) (speed a b η χ u e F h) h := by
  have hp := ha.plateau_pos he
  have hi := hr.integrable hp he hb hf e
  have hm := ((hr.main hp he ht hb hf e h).const_mul (2*a.p/η)).add (hr.rest hp he hb hf e h)
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := (corrected a b η χ u e F)) (F' := (differential a b η χ u e F))
    (bound := fun _ => 2*a.p/η*(plateau a η)+η*(16*a.M^2)) (s := univ)
    univ_mem (Eventually.of_forall fun t => (hi t).aestronglyMeasurable)
    (hi h) hm.aestronglyMeasurable ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun X t _ => dominator ha he ht hb hf b u e t X
  exact Eventually.of_forall fun X t _ => differential_deriv hp he hf b u e t X

lemma Readable.mass_deriv (hr : Readable a b η χ u) (ha : a.Valid) (he : 0 < η)
    (ht : η*(2*a.M) ≤ (plateau a η)/2) (hb : BoundedPair a η χ) (hf : CarrierPair a η χ F)
    (h) : ∃ v, HasDerivAt (mass a b η χ u .mixed F) v h ∧
       |v-massSlope a b η χ u F h| ≤ (16*a.M^2)*η := by
  have hp := ha.plateau_pos he
  refine ⟨_,(hr.diff ha he ht hb hf .mixed h).2,?_⟩
  have hm := hr.main hp he ht hb hf .mixed h
  have hg := hr.rest hp he hb hf .mixed h
  change |speed a b η χ u .mixed F h - 2*a.p/η*(∫ X, mainTerm a b η χ u .mixed F h X ∂dx)| ≤ _
  unfold speed differential
  rw [integral_add ((hm.const_mul _)) hg,integral_const_mul,add_sub_cancel_left,
    ← Real.norm_eq_abs,mul_comm _ η]
  refine (norm_integral_le_of_norm_le_const (C := η*(16*a.M^2)) ?_).trans_eq (by simp)
  exact Eventually.of_forall fun X => by
    rw [Real.norm_eq_abs]
    exact residual_bound hp he hb hf b u .mixed h X

end Spatial
end DelayedHopf
