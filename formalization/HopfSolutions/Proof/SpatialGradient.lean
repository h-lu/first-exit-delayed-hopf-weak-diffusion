module

public import HopfSolutions.Proof.SpatialPower

/-! Derivative and uniform bound for the carrier correction. -/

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

def flux (a : Data) (η χ : ℝ) (F : Waves) (i : Side) (h : ℝ) (X : Space) :=
  let t := time a η χ h
  let p := ‖F i t X‖^2
  2*(a.M*p-p*(p+2*‖F i.other t X‖^2))

def gradient (a : Data) (η χ : ℝ) (F : Waves) (h : ℝ) (X : Space) :=
  flux a η χ F .plus h X + flux a η χ F .minus h X

lemma flux_bound (hb : BoundedPair a η χ) (hf : CarrierPair a η χ F) (i h X) :
    |flux a η χ F i h X| ≤ 8*a.M^2 := by
  let t := time a η χ h
  have h₀ := sq_nonneg ‖F i t X‖
  have h₁ := sq_nonneg ‖F i.other t X‖
  have h₂ := hb.2 _ hf i t X
  have h₃ := hb.2 _ hf i.other t X
  have hp := h₀.trans h₂
  have h₄ := mul_le_mul h₂ (add_le_add h₂ (mul_le_mul_of_nonneg_left h₃ zero_le_two))
    (add_nonneg h₀ (mul_nonneg zero_le_two h₁)) hp
  dsimp only [flux]
  apply abs_le.mpr
  constructor <;> linarith only [h₄,mul_nonneg hp h₀,mul_le_mul_of_nonneg_left h₂ hp,
    mul_nonneg h₀ (add_nonneg h₀ (mul_nonneg zero_le_two h₁)),sq_nonneg a.M]

lemma gradient_bound (hb : BoundedPair a η χ) (hf : CarrierPair a η χ F) (h X) :
    |gradient a η χ F h X| ≤ 16*a.M^2 := by
  apply (abs_add_le ..).trans
  linarith only [flux_bound hb hf .plus h X, flux_bound hb hf .minus h X]

lemma gradient_cont (hf : CarrierPair a η χ F) (h) : Continuous (gradient a η χ F h) := by
  have hc (i : Side) := ((hf i).1 (time a η χ h)).norm.pow 2
  have hf' (i : Side) : Continuous (flux a η χ F i h) :=
    ((continuous_const.mul (hc i)).sub ((hc i).mul
      ((hc i).add (continuous_const.mul (hc i.other))))).const_mul _
  exact (hf' .plus).add (hf' .minus)

lemma time_deriv (he : 0 < η) (a χ h) : HasDerivAt (time a η χ) 1 h := by
  have ht := ((((hasDerivAt_id' h).const_mul (η^3)).const_add (sc a η χ)).sub_const
    (s₀ a η)).div_const (η^3)
  rw [mul_one,div_self (pow_pos he 3).ne'] at ht
  exact ht

lemma gradient_deriv (he : 0 < η) (hf : CarrierPair a η χ F) (h X) :
    HasDerivAt (fun t => wavePower a η χ F t X) (gradient a η χ F h X) h := by
  have hh (i : Side) : HasDerivAt (fun s => ‖F i (time a η χ s) X‖^2)
      (flux a η χ F i h X) h := by
    have ht := (Carrier.power_ode hf X i _).comp h (time_deriv he a χ h)
    rw [mul_one] at ht
    exact ht
  exact (hh .plus).add (hh .minus)

end Spatial
end DelayedHopf
