module

public import HopfSolutions.Proof.PicardRestriction

/-! Radial and time errors of the reconstructed complex field. -/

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

def squareError (a : Data) (F : Family) :=
  initial*rev initial*(expF (pair (solve a F))-1)-defect a

def rotateRate (a : Data) : Family := fun d _ _ => speed d.χ (plateau a d.η)

lemma square_eq (a F d t) (x : ℝ) :
    ‖squareError a F d t x‖ = |‖field a F d t x‖^2-(plateau a d.η)| := by
  have e : squareError a F d t x = ((‖field a F d t x‖^2-(plateau a d.η):ℝ):ℂ) := by
    simp only [squareError,defect,Pi.sub_apply,Pi.mul_apply,Pi.one_apply,initial,base,
      rev,mirror_real,Complex.mul_conj,Complex.normSq_eq_norm_sq,exp_pair,field,wave_power,
      Complex.ofReal_sub,Complex.ofReal_mul]
    ring
  rw [e,Complex.norm_real,Real.norm_eq_abs]

lemma rotateRate_eq (a) :
    rotateRate a = base a-fixed Complex.I-reaction*base a := by
  funext d t z
  exact speed_law d.χ (plateau a d.η)

namespace Approximation

variable (h : Approximation a l F) (q : Regime a l)
include h q

lemma square_size : Size l (3/4) 12 (squareError a F) :=
  (((h.form q).radial.increment q.vanishes (by decide)).left
    (((initial_size q).right (initial_size q).reflected).narrow (by norm_num))).sub
      ((defect_size q).narrow (by norm_num))

lemma slow_size : Size l (3/4) 12 (velocity a F*field a F) :=
  (solution_velocity q h.reg h.size).2.right (h.field_size q)

lemma speed_reg : Regular l (3/4) (rateField a F) := by
  have hr : Regular l (3/4) (rotateRate a) :=
    Eventually.of_forall fun _ => ⟨fun _ _ _ _ => analyticAt_const,fun _ _ => continuousOn_const⟩
  exact (hr.add (solution_velocity q h.reg h.size).1).mul (h.field_reg q)

lemma speed_size : Size l (3/4) 0 (rateField a F) := by
  have hr : Size l (3/4) 0 (rotateRate a) := by
    rw [rotateRate_eq]
    exact ((base_size q _).sub (fixed_size ..)).sub ((reaction_size q _).right (base_size q _))
  exact (hr.add (solution_velocity q h.reg h.size).2.bounded).right (h.field_size q)

end Approximation

end Picard
end DelayedHopf
