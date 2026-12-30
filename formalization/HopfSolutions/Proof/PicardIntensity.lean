module

public import HopfSolutions.Proof.PicardApproximation

/-! Exact cancellation of the frozen carrier in the real radial equation. -/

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

lemma pair_real (F : Family) (d t) (x : ℝ) :
    pair F d t x = F d t x+conj (F d t (x:ℝ)) := by
  simp [pair,rev,mirror]

lemma exp_pair (F : Family) (d t) (x : ℝ) :
    expF (pair F) d t x = ((‖expF F d t x‖^2:ℝ):ℂ) := by
  rw [expF,pair_real,Complex.exp_add,Complex.exp_conj,Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  rfl

lemma wave_power (a U d t) (x : ℝ) :
    ‖wave a U d t x‖^2 = ‖d.f x‖^2*‖expF U d t x‖^2 := by
  simp only [wave,Pi.mul_apply,background,rotation,initial,norm_mul,turn_norm,one_mul,mul_pow]

lemma cubic_real (a U d t) (x : ℝ) :
    cubic a U d t x =
      beta d.χ*(((plateau a d.η):ℂ)-(‖wave a U d t x‖^2:ℝ)+(plateau a d.η)*pair U d t x) := by
  have h : defect a d t x = (((plateau a d.η)-‖d.f x‖^2:ℝ):ℂ) := flaw_real ..
  simp only [cubic,remainder,Pi.mul_apply,Pi.sub_apply,Pi.one_apply,h,wave_power,
    exp_pair,base,reaction,Complex.ofReal_sub,Complex.ofReal_mul]
  ring

end Picard
end DelayedHopf
