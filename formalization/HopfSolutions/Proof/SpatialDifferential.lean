module

public import HopfSolutions.Proof.SpatialGradient

/-! Exact derivative of the corrected integrand on the full line of heights. -/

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

def mainTerm (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (e : Extraction)
    (F : Waves) (h : ℝ) (X : Space) :=
  (1-η*(wavePower a η χ F) h X/(plateau a η))*(response a b η χ u e) h X

def residual (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (e : Extraction)
    (F : Waves) (h : ℝ) (X : Space) :=
  η*(1-(profile a b η χ u e) h X/(plateau a η))*gradient a η χ F h X

def differential (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (e : Extraction)
    (F : Waves) (h : ℝ) (X : Space) :=
  2*a.p/η*mainTerm a b η χ u e F h X+residual a b η χ u e F h X

lemma raw_deriv (a b η χ u e h X) :
    HasDerivAt (fun t => (Logistic.raw a b η χ u e) t X) (a.p/η*(Logistic.raw a b η χ u e) h X) h := by
  have ht := (((((hasDerivAt_id' h).sub_const (gap a η X)).div_const η).const_mul a.p).exp).const_mul
    (amplitude a b η χ u e X)
  convert ht using 1 <;> try rfl
  unfold Logistic.raw Logistic.slope
  ring

lemma logistic_deriv {g : ℝ → ℝ} (hp : 0 < P)
    (hg : HasDerivAt g (p*g h) h) :
    HasDerivAt (fun t => Logistic.curve P (g t)) (2*p*Logistic.weight P (Logistic.curve P (g h))) h := by
  have hh := hg.pow 2
  have hh' := (hh.const_mul P).div (hh.const_add P) (add_pos_of_pos_of_nonneg hp (sq_nonneg (g h))).ne'
  convert hh' using 1 <;> try rfl
  rw [Logistic.weight_curve hp]
  simp only [Pi.pow_apply]
  push_cast
  ring

lemma profile_deriv (hp : 0 < (plateau a η)) (b χ u e h X) :
    HasDerivAt (fun t => (profile a b η χ u e) t X) (2*a.p/η*(response a b η χ u e) h X) h := by
  rw [response,mul_div_assoc]
  by_cases hx : X ∈ (sublevel a η b.g₀)
  · simp_rw [Logistic.profile_eq hp hx]
    exact logistic_deriv hp (raw_deriv ..)
  simp_rw [Logistic.outside hx]
  simpa only [Logistic.weight,zero_mul,mul_zero] using hasDerivAt_const h (0:ℝ)

lemma differential_deriv (hp : 0 < (plateau a η)) (he : 0 < η) (hf : CarrierPair a η χ F)
    (b u e h X) :
    HasDerivAt (fun t => (corrected a b η χ u e F) t X) (differential a b η χ u e F h X) h := by
  have hw := profile_deriv hp b χ u e h X
  have hg := gradient_deriv he hf h X
  have hh := hw.add ((((hw.div_const (plateau a η)).const_sub 1).const_mul η).mul hg)
  convert hh using 1 <;> try rfl
  unfold differential mainTerm residual
  ring

end Spatial
end DelayedHopf
