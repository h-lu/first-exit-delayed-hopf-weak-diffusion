module

public import HopfSolutions.Proof.PicardRates

/-! The stable radial projection and its neutral complement. -/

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

def radial (a : Data) (F : Family) := damp a (pair F)
def halfBeta := reaction*fixed (1/2)
def solve (a : Data) (F : Family) := free F+halfBeta*(radial a F-pair (free F))

lemma rev_rev (F : Family) : rev (rev F) = F := by
  funext d t z
  simp [rev,mirror]

lemma rev_add (F G : Family) : rev (F+G) = rev F+rev G := by
  funext d t z
  simp [rev,mirror]

lemma rev_mul (F G : Family) : rev (F*G) = rev F*rev G := by
  funext d t z
  simp [rev,mirror]

lemma rev_pair (F : Family) : rev (pair F) = pair F := by
  rw [pair,rev_add,rev_rev,add_comm]

lemma rev_convolve (κ F) : rev (convolve κ F) = convolve κ (rev F) := by
  funext d t z
  simp only [rev,mirror,convolve,duhamel,← Arc.conj_integral,map_mul,kernel,Complex.conj_ofReal]

lemma rev_radial (a F) : rev (radial a F) = radial a F := by
  rw [radial,damp,rev_convolve,rev_pair]

lemma beta_project : halfBeta+rev halfBeta = 1 := by
  funext d t z
  simp only [halfBeta,rev,mirror,Pi.add_apply,Pi.mul_apply,Pi.one_apply,reaction,fixed,beta,
    map_add,map_mul,map_one,Complex.conj_I,Complex.conj_ofReal,map_div₀,Complex.conj_ofNat]
  ring

lemma pair_solve (a F) : pair (solve a F) = radial a F := by
  have h := beta_project
  rw [solve,pair,rev_add,rev_mul,rev_sub,rev_radial,rev_pair]
  rw [add_add_add_comm,← add_mul,h,one_mul,← pair,add_sub_cancel]

lemma solve_zero (a F d z) : solve a F d 0 z = 0 := by
  simp [solve,radial,free,damp,convolve,pair,rev,mirror,duhamel_zero]

end Picard
end DelayedHopf
