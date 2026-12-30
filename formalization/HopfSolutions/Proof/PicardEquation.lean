module

public import HopfSolutions.Proof.PicardIntensity

/-! Returning from logarithmic variables to the original complex equation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Picard

open Metric Persist
variable {a : Data} {η χ s t r R x y v δ A B C D H K M P : ℝ}
variable {X : Space} {f g : ℂ → ℂ} {u : Trajectory} {z w : ℂ} {n m : ℕ}

variable {d : Frame} {l : Filter Frame} {F G U W V : Family}
variable {k b : ℝ} {κ : Frame → ℝ} {φ ψ : ℝ → ℂ}

lemma scalar_equation (p s β w w' g H J q L : ℂ) (hi : w'*w = 1) :
    (p-Complex.I-β*p+(g-β*p*q))*w -
      ((s-Complex.I)*w+H-β*L*w+J) =
    (g-((H+J)*w'+(s-p)+β*(p-L+p*q)))*w := by
  linear_combination (H+J)*hi

lemma equation (a F d t) (x : ℝ) (hf : initial d t x ≠ 0) :
    let W := field a F d t x
    rateField a F d t x -
      ((((era d.η d.s t:ℝ):ℂ)-Complex.I)*W +
      heat a (field a F) d t x-beta d.χ*(‖W‖^2:ℝ)*W+feed a d t x) =
      (F-load a (solve a F)) d t x*W := by
  dsimp only
  rw [show (F-load a (solve a F)) d t x = F d t x-
    (drive a (solve a F) d t x*reciprocal a (solve a F) d t x+
      drift a d t x+cubic a (solve a F) d t x) from rfl]
  rw [cubic_real,rateField,speed_law,drift,Complex.ofReal_sub]
  simp only [velocity,Pi.sub_apply,Pi.mul_apply,base,reaction,drive,Pi.add_apply,field]
  exact scalar_equation _ _ _ _ _ _ _ _ _ _ (inverse_eq hf a (solve a F))

lemma field_zero (a F d z) : field a F d 0 z = d.f z := by
  simp only [field,wave,background,rotation,turn_zero,initial,expF,Pi.mul_apply,
    solve_zero,Complex.exp_zero,one_mul,mul_one]

lemma field_deriv (a) (hf : RegularAt d r (F d)) (ht : t ∈ (life d.η)) (hz : z ∈ patch d r) :
    HasDerivWithinAt (fun s => field a F d s z) (rateField a F d t z) (life d.η) t := by
  have h := ((turn_deriv d.χ (plateau a d.η) t).mul_const (d.f z)).hasDerivWithinAt.mul
    (solve_deriv a hf ht hz).cexp
  convert h using 1
  · rfl
  simp only [rateField,field,wave,background,rotation,initial,expF,Pi.mul_apply]
  ring

end Picard
end DelayedHopf
