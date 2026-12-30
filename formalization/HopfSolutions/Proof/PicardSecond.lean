module

public import HopfSolutions.Proof.PicardDerivative

/-! The second derivative and its differences on nested disks. -/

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

def second (F : Family) := dz (dz F)

lemma Size.second_order (h : Size l r n F) (hf : Regular l r F) (hr : R < r) :
    Size l R n (second F) :=
  (h.gradient hf (show (r+R)/2 < r by linarith)).gradient
    ((hf.gradient h).narrow (by linarith)) (by linarith)

lemma Regular.twice (hf : Regular l r F) (h : Size l r n F) (hr : R < r) :
    Regular l R (second F) :=
  ((hf.gradient h).narrow hr.le).gradient (h.gradient hf hr)

lemma Size.second_sub (h : Size l r n (F-G)) (hf : Regular l r F) (hg : Regular l r G)
    (h₁ : Size l r 0 F) (h₂ : Size l r 0 G) (hr : R < r) :
    Size l R n (second F-second G) :=
  (h.dz_sub hf hg (show (r+R)/2 < r by linarith)).dz_sub
    ((hf.gradient h₁).narrow (by linarith)) ((hg.gradient h₂).narrow (by linarith))
    (by linarith)

def power (n : ℕ) : Family := fun d _ _ => (scale d n:ℂ)

lemma power_size (l r n) : Size l r n (power n) := by
  refine ⟨1,zero_lt_one,Eventually.of_forall fun d t _ z _ => ?_⟩
  rw [power,Complex.norm_real,Real.norm_of_nonneg (scale_pos d n).le,one_mul]

lemma power_regular (l r n) : Regular l r (power n) :=
  Eventually.of_forall fun _ => ⟨fun _ _ _ _ => analyticAt_const,fun _ _ => continuousOn_const⟩

def coeff (a : Data) : ℂ := a.R-Complex.I*a.D

def heat (a : Data) (F : Family) := second F*power 11*fixed (coeff a)

end Picard
end DelayedHopf
