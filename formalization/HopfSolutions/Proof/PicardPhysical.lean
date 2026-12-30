module

public import HopfSolutions.Proof.PicardModulus

/-! Identification of the physical vector field along the reconstructed real path. -/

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

open DampingEnergy

def rhs (a : Data) (η χ : ℝ) (X : Space) (s : ℝ) (f : ℝ → ℂ) (x : ℝ) :=
  ((s:ℂ)-Complex.I)*f x+diffusion a*LocalPDE.lap (η^2) f x-
    beta χ*(‖f x‖^2:ℝ)*f x+(η:ℂ)^2*forcing a (X+(x:Space))

lemma lap_eq (a η f x) :
    diffusion a * LocalPDE.lap (η^2) f x =
      (eps η:ℂ)*coeff a*iteratedDeriv 2 f x := by
  rw [LocalPDE.lap,Complex.real_smul,eps,show (η^2)^2 = η^4 by ring]
  unfold diffusion coeff
  ring

lemma local_value (hx : |x| ≤ reach d.η) (F t) :
    localize F d t x = F d t x := (local_eq hx F t).eq_of_nhds

lemma local_lap (a) (h : AnalyticAt ℂ (F d t) (x:ℂ)) (hx : |x| ≤ reach d.η) :
    diffusion a * LocalPDE.lap (d.η^2) (localize F d t) x = heat a F d t x := by
  rw [lap_eq,(local_eq hx F t).iteratedDeriv_eq 2,second_axis h,heat_eq _ _ _ _ _ h]

lemma physical (h : AnalyticAt ℂ (field a F d t) (x:ℂ))
    (hx : |x| ≤ reach d.η) (hn : initial d t x ≠ 0) :
    localize (rateField a F) d t x -
      rhs a d.η d.χ d.X (era d.η d.s t) (localize (field a F) d t) x =
    ((F-load a (solve a F))*field a F) d t x := by
  rw [local_value hx,rhs,local_value hx,local_lap a h hx,← feed_real a d t]
  exact equation a F d t x hn

end Picard
end DelayedHopf
