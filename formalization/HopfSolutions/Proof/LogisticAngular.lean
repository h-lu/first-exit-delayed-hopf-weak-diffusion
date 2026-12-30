module

public import HopfSolutions.Proof.LogisticRay

/-! The radial logarithmic derivative and the exact angular velocity. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Logistic

variable {a : Data} {b : Setup} {η χ χ₀ c h k K B v p P ρ s t y z x r l M D w : ℝ}
variable {X : Space} {u : Trajectory} {e : Extraction} {d : ℕ} {V : Variations}

lemma radius_rate (hp : 0 < P) (p y) :
    (p*y*den P y - y*(p*y^2/P/den P y))/den P y^2 =
      p*(1-curve P y/P)*radius P y := by
  rw [radius,← radius_sq hp,radius]
  have hd := den_pos hp y
  field_simp

lemma radius_deriv (hp : 0 < P) (p x t) :
    HasDerivAt (fun s => radius P (ray p x s))
      (p*(1-curve P (ray p x t)/P)*radius P (ray p x t)) t := by
  rw [← radius_rate hp]
  exact (ray_deriv p x t).div (den_deriv hp p x t) (den_pos hp _).ne'

lemma angle_deriv (hp : 0 < p) (hP : 0 < P) (χ x t) :
    HasDerivAt (angle p P χ x) (-1-χ*curve P (ray p x t)) t := by
  have hh := (((ray_deriv p x t).pow 2).const_add P).log
    (by positivity : P+(ray p x t)^2 ≠ 0)
  have h := (hasDerivAt_id' t).neg.sub
    ((hh.sub_const (Real.log (P+x^2))).const_mul (χ*P/(2*p)))
  convert h using 1
  · rfl
  norm_num [curve]
  field_simp

lemma angle_zero (p P χ x) : angle p P χ x 0 = 0 := by simp [angle,ray]

def axis (p P χ x : ℝ) (c : ℂ) (t : ℝ) :=
  c*Complex.exp ((angle p P χ x t : ℂ)*Complex.I)

lemma axis_norm {c : ℂ} (hc : ‖c‖ = 1) (p P χ x t) : ‖axis p P χ x c t‖ = 1 := by
  simp [axis,hc,Complex.norm_exp]

lemma axis_deriv (hp : 0 < p) (hP : 0 < P) (χ x c t) :
    HasDerivAt (axis p P χ x c)
      (((-1-χ*curve P (ray p x t):ℝ):ℂ)*Complex.I*axis p P χ x c t) t := by
  unfold axis
  convert (((angle_deriv hp hP χ x t).ofReal_comp.mul_const Complex.I).cexp.const_mul c) using 1
  ring

end Logistic
end DelayedHopf
