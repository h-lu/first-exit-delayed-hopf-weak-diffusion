module

public import HopfSolutions.Proof.SpatialIntegral

/-! Spatially averaged sensitivity and a lower bound for the predicted mass slope. -/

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

def average (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (h : ℝ) :=
  ∫ X, sensitivity a b η χ u h X ∂dx

lemma average_nn (hp : 0 < (plateau a η)) (b χ u h) : 0 ≤ (average a b η χ u) h :=
  integral_nonneg fun X => (Logistic.sensitivity_mem hp b χ u h X).1

lemma average_le (hp : 0 < (plateau a η)) (hi : Integrable ((sensitivity a b η χ u) h) dx) : (average a b η χ u) h ≤ (plateau a η) := by
  have hh := integral_mono hi (integrable_const (plateau a η)) (fun X =>
    (response_range hp b χ u .mixed h X).2)
  simpa only [average,integral_const,probReal_univ,one_smul] using hh

lemma predicted (ha : a.Valid) (he : 0 < η) (ht : η*(2*a.M) ≤ (plateau a η)/2)
    (hb : BoundedPair a η χ) (hf : CarrierPair a η χ F)
    (hr : Readable a b η χ u) (h) :
    a.p*(average a b η χ u) h/η ≤ (massSlope a b η χ u F h) := by
  have hp := ha.plateau_pos he
  have hi := (hr.integrable_response hp .mixed h).const_mul (1/2)
  have hh := integral_mono hi (hr.main hp he ht hb hf .mixed h)
    (fun X => (main_bounds hp he ht hb hf b u .mixed h X).1)
  rw [integral_const_mul] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (div_pos (mul_pos zero_lt_two ha.p_pos) he).le)
  change a.p*(average a b η χ u) h/η ≤ 2*a.p/η*(1/2*(average a b η χ u) h)
  exact le_of_eq (by ring)

def Allow (a : Data) (b : Setup) (χ₀ h₁ : ℝ) (e : Extraction) :=
  match e with
  | .mixed => True
  | .forced => Replacement a b χ₀ h₁

lemma mass_distance (ha : a.Valid) (he : 0 < η) (ht : η*(2*a.M) ≤ (plateau a η)/2)
    (hb : BoundedPair a η χ) (hf : CarrierPair a η χ F)
    (hr : Readable a b η χ u) (hg : ∀ X, |(profile a b η χ u Extraction.forced) h X-(profile a b η χ u Extraction.mixed) h X| ≤ δ*(sensitivity a b η χ u) h X) :
    |(mass a b η χ u Extraction.forced F) h-(mass a b η χ u Extraction.mixed F) h| ≤ δ*(average a b η χ u) h := by
  have hp := ha.plateau_pos he
  have hi := hr.integrable hp he hb hf
  have hd : Integrable ((sensitivity a b η χ u) h) dx := hr.integrable_response hp .mixed h
  rw [mass,mass,← integral_sub (hi .forced h) (hi .mixed h),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hd.const_mul δ) ?_).trans_eq
    (by rw [integral_const_mul]; rfl)
  apply Eventually.of_forall
  intro X
  have hh := factor_range hp he ht hb hf h X
  have h₀ : (corrected a b η χ u Extraction.forced F) h X-(corrected a b η χ u Extraction.mixed F) h X = (1-η*(wavePower a η χ F) h X/(plateau a η))*((profile a b η χ u Extraction.forced) h X-(profile a b η χ u Extraction.mixed) h X) := by
    rw [load_eq,load_eq]
    ring
  rw [Real.norm_eq_abs,h₀,abs_mul,abs_of_nonneg (show 0 ≤ 1-η*(wavePower a η χ F) h X/(plateau a η) by linarith [hh.1])]
  exact (mul_le_of_le_one_left (abs_nonneg _) hh.2).trans (hg X)

end Invert
end DelayedHopf
