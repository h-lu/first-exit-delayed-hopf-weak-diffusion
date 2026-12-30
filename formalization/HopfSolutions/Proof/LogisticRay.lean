module

public import HopfSolutions.Proof.LogisticCurve
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Radius and accumulated phase on a growing logistic trajectory. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Logistic

variable {a : Data} {b : Setup} {η χ χ₀ c h k K B v p P ρ s t y z x r l M D w : ℝ}
variable {X : Space} {u : Trajectory} {e : Extraction} {d : ℕ} {V : Variations}

def ray (p x t : ℝ) := x*Real.exp (p*t)
def den (P y : ℝ) := Real.sqrt (1+y^2/P)
def radius (P y : ℝ) := y/den P y
def angle (p P χ x t : ℝ) :=
  -t - (χ*P/(2*p))*(Real.log (P+ray p x t ^ 2) - Real.log (P+x^2))

lemma ray_deriv (p x t) : HasDerivAt (ray p x) (p*ray p x t) t := by
  unfold ray
  convert (((hasDerivAt_id' t).const_mul p).exp.const_mul x) using 1
  ring

lemma den_one (hp : 0 < P) (y) : 1 ≤ den P y :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))

lemma den_pos (hp : 0 < P) (y) : 0 < den P y := zero_lt_one.trans_le (den_one hp y)

lemma den_sq (hp : 0 < P) (y) : den P y ^ 2 = 1+y^2/P :=
  Real.sq_sqrt (by positivity)

lemma radius_nn (hp : 0 < P) (hx : 0 ≤ x) : 0 ≤ radius P x := div_nonneg hx (den_pos hp x).le

lemma radius_le (hp : 0 < P) (hx : 0 ≤ x) : radius P x ≤ x := div_le_self hx (den_one hp _)

lemma radius_sq (hp : 0 < P) (x) : radius P x ^ 2 = curve P x := by
  rw [radius,div_pow,den_sq hp,curve]
  field_simp

lemma radius_gap (hp : 0 < P) (hx : 0 ≤ x) : x - radius P x ≤ x^3/P := by
  have h := den_one hp x
  have h' := den_pos hp x
  have he : den P x - 1 ≤ x^2/P := by nlinarith only [den_sq hp x,h]
  rw [radius,sub_div' h'.ne']
  apply (div_le_self (by nlinarith only [mul_le_mul_of_nonneg_left h hx]) h).trans
  linarith only [show x*(x^2/P) = x^3/P by ring,mul_le_mul_of_nonneg_left he hx]

lemma den_deriv (hp : 0 < P) (p x t) :
    HasDerivAt (fun s => den P (ray p x s)) (p*(ray p x t)^2/P/den P (ray p x t)) t := by
  have h := ((((ray_deriv p x t).pow 2).div_const P).const_add 1).sqrt
    (by positivity : 1 + ray p x t ^ 2 / P ≠ 0)
  convert h using 1 <;> unfold den <;> norm_num <;> ring

end Logistic
end DelayedHopf
