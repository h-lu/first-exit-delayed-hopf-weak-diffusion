module

public import HopfSolutions.Proof.PicardSplit

/-! Exact differential equation for each correction, including both time endpoints. -/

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

lemma free_deriv (hf : RegularAt d r (F d)) (ht : t ∈ (life d.η)) (hz : z ∈ patch d r) :
    HasDerivWithinAt (fun s => free F d s z) (F d t z) (life d.η) t := by
  simpa only [Complex.ofReal_zero,zero_mul,sub_zero] using!
    duhamel_deriv 0 (hf.time z hz) ht

lemma free_pair_deriv (hf : RegularAt d r (F d)) (ht : t ∈ (life d.η)) (hz : z ∈ patch d r) :
    HasDerivWithinAt (fun s => pair (free F) d s z) (pair F d t z) (life d.η) t :=
  (free_deriv hf ht hz).add (free_deriv hf ht (patch_conj hz)).star

lemma radial_deriv (a) (hf : RegularAt d r (F d)) (ht : t ∈ (life d.η)) (hz : z ∈ patch d r) :
    HasDerivWithinAt (fun s => radial a F d s z)
      (pair F d t z-(rate a d:ℂ)*radial a F d t z) (life d.η) t :=
  duhamel_deriv (rate a d) ((hf.time z hz).add (hf.time _ (patch_conj hz)).star) ht

def velocity (a : Data) (F : Family) := F-reaction*base a*pair (solve a F)

lemma solve_deriv (a) (hf : RegularAt d r (F d)) (ht : t ∈ (life d.η)) (hz : z ∈ patch d r) :
    HasDerivWithinAt (fun s => solve a F d s z) (velocity a F d t z) (life d.η) t := by
  have hh := (free_deriv hf ht hz).add
    (((radial_deriv a hf ht hz).sub (free_pair_deriv hf ht hz)).const_mul (beta d.χ*(1/2)))
  convert hh using 1
  · rfl
  simp only [velocity,pair_solve,Pi.sub_apply,Pi.mul_apply,reaction,base,rate,Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  ring

end Picard
end DelayedHopf
