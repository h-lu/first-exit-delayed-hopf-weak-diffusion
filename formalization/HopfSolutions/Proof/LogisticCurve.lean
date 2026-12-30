module

public import HopfSolutions.Proof.Basic

/-! The squared logistic curve, extended continuously across a zero seed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Logistic

variable {a : Data} {b : Setup} {η χ χ₀ c h k K B v p P ρ s t y z x r l M D w : ℝ}
variable {X : Space} {u : Trajectory} {e : Extraction} {d : ℕ} {V : Variations}

def curve (P x : ℝ) : ℝ := P*x^2/(P+x^2)
def weight (P w : ℝ) : ℝ := w*(1-w/P)

@[simp] lemma curve_zero (P) : curve P 0 = 0 := by simp [curve]

lemma curve_inv (hp : 0 < P) (hx : x ≠ 0) :
    curve P x = (P⁻¹ + (x^2)⁻¹)⁻¹ := by
  unfold curve
  field_simp
  ring

lemma curve_nn (hp : 0 < P) (x) : 0 ≤ curve P x := by unfold curve; positivity

lemma curve_pos (hp : 0 < P) (hx : 0 < x) : 0 < curve P x := by unfold curve; positivity

lemma curve_upper (hp : 0 < P) (x) : curve P x < P := by
  rw [curve,div_lt_iff₀ (by positivity)]
  nlinarith [sq_pos_of_pos hp]

lemma curve_le (hp : 0 < P) (x) : curve P x ≤ x^2 := by
  rw [curve,div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (x^2)]

lemma curve_mono (hp : 0 < P) (hx : 0 ≤ x) (hy : x ≤ y) : curve P x ≤ curve P y := by
  rw [curve,curve,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hy 2) (sq_nonneg P)]

lemma curve_strict (hp : 0 < P) (hx : 0 ≤ x) (hy : x < y) : curve P x < curve P y := by
  rw [curve,curve,div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hy hx (by decide : 2 ≠ 0))
    (sq_pos_of_pos hp)]

lemma curve_gap (hp : 0 < P) (x) : 1-curve P x/P = P/(P+x^2) := by
  unfold curve
  field_simp
  ring

lemma curve_diff (hp : 0 < P) (x y) :
    curve P y - curve P x = P^2*(y^2-x^2)/((P+x^2)*(P+y^2)) := by
  unfold curve
  field_simp
  ring

lemma weight_nn (hp : 0 < P) (hw : w ∈ Icc (0:ℝ) P) : 0 ≤ weight P w :=
  mul_nonneg hw.1 (sub_nonneg.mpr ((div_le_one hp).mpr hw.2))

lemma weight_le (hp : 0 < P) (hw : 0 ≤ w) : weight P w ≤ w :=
  mul_le_of_le_one_right hw (sub_le_self _ (by positivity))

lemma weight_curve (hp : 0 < P) (x) :
    weight P (curve P x) = P^2*x^2/(P+x^2)^2 := by
  rw [weight,curve_gap hp,curve]
  field_simp

lemma weight_small (hp : 0 < P) (hx : x^2 ≤ P) :
    x^2 ≤ 4*weight P (curve P x) := by
  rw [weight_curve hp,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have h := pow_le_pow_left₀ (show 0 ≤ P+x^2 by positivity)
    (by linarith : P+x^2 ≤ 2*P) 2
  nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg x)]

lemma curve_cont (hp : 0 < P) : Continuous (curve P) := by
  unfold curve
  exact (continuous_const.mul (continuous_id.pow 2)).div
    (continuous_const.add (continuous_id.pow 2)) (fun x => by change P+x^2 ≠ 0; positivity)

end Logistic
end DelayedHopf
