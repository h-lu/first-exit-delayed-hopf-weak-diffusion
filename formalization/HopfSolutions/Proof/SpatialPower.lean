module

public import HopfSolutions.Proof.SpatialRegular

/-! The incomplete wave energy, logistic sensitivity and integrability over the circle. -/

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

def time (a : Data) (η χ h : ℝ) := (stamp a η χ h-s₀ a η)/η^3

def wavePower (a : Data) (η χ : ℝ) (F : Waves) (h : ℝ) (X : Space) :=
  ‖F .plus (time a η χ h) X‖^2 + ‖F .minus (time a η χ h) X‖^2

def response (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (e : Extraction)
    (h : ℝ) (X : Space) :=
  Logistic.weight (plateau a η) (profile a b η χ u e h X)

lemma wave_range (hb : BoundedPair a η χ) (hf : CarrierPair a η χ F) (h X) :
    (wavePower a η χ F) h X ∈ Icc 0 (2*a.M) := by
  rw [two_mul]
  exact ⟨add_nonneg (sq_nonneg _) (sq_nonneg _),add_le_add
    (hb.2 _ hf .plus _ _) (hb.2 _ hf .minus _ _)⟩

lemma wave_cont (hf : CarrierPair a η χ F) (h) : Continuous ((wavePower a η χ F) h) :=
  (((hf .plus).1 _).norm.pow 2).add (((hf .minus).1 _).norm.pow 2)

lemma balance (hp : 0 < P) (hw : w ∈ Ico 0 P) : 1-w/P ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr ((div_le_one hp).mpr hw.2.le),sub_le_self _ (div_nonneg hw.1 hp.le)⟩

lemma response_range (hp : 0 < (plateau a η)) (b χ u e h X) :
    (response a b η χ u e) h X ∈ Icc 0 (plateau a η) := by
  have hw := Logistic.mem hp b χ u e h X
  exact ⟨Logistic.weight_nn hp ⟨hw.1,hw.2.le⟩,(Logistic.weight_le hp hw.1).trans hw.2.le⟩

lemma load_eq (a b η χ u e F h X) :
    (corrected a b η χ u e F) h X = (profile a b η χ u e) h X+η*(1-(profile a b η χ u e) h X/(plateau a η))*(wavePower a η χ F) h X := rfl

lemma correction (he : 0 < η) (hp : 0 < (plateau a η)) (hb : BoundedPair a η χ)
    (hf : CarrierPair a η χ F) (b u e h X) :
    (corrected a b η χ u e F) h X-(profile a b η χ u e) h X ∈ Icc 0 (η*(2*a.M)) := by
  have he' := balance hp (Logistic.mem hp b χ u e h X)
  have hw := wave_range hb hf h X
  rw [load_eq,add_sub_cancel_left]
  exact ⟨mul_nonneg (mul_nonneg he.le he'.1) hw.1,mul_le_mul
    (mul_le_of_le_one_right he.le he'.2) hw.2 hw.1 he.le⟩

lemma bounded (hf : Measurable f) (hk : ∀ X, f X ∈ Icc 0 K) :
    Integrable f dx := by
  apply (integrable_const K).mono' hf.aestronglyMeasurable
  exact Eventually.of_forall fun X => by
    rw [Real.norm_of_nonneg (hk X).1]
    exact (hk X).2

lemma Readable.integrable_response (hr : Readable a b η χ u) (hp : 0 < (plateau a η)) (e h) :
    Integrable ((response a b η χ u e) h) dx := by
  have hm := hr e h
  exact bounded (hm.mul (measurable_const.sub (hm.div_const _))) (response_range hp b χ u e h)

lemma Readable.integrable (hr : Readable a b η χ u) (hp : 0 < (plateau a η)) (he : 0 < η)
    (hb : BoundedPair a η χ) (hf : CarrierPair a η χ F) (e h) :
    Integrable ((corrected a b η χ u e F) h) dx := by
  have hm := hr e h
  apply bounded (f := corrected a b η χ u e F h) (K := (plateau a η)+η*(2*a.M)) (hm.add ((measurable_const.mul
    (measurable_const.sub (hm.div_const _))).mul (wave_cont hf h).measurable))
  intro X
  have hw := Logistic.mem hp b χ u e h X
  have hh := correction he hp hb hf b u e h X
  exact ⟨by linarith only [hw.1,hh.1],by linarith only [hw.2,hh.2]⟩

end Spatial
end DelayedHopf
