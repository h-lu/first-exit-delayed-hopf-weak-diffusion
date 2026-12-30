module

public import HopfSolutions.Proof.PicardEvolution

/-! Linearity on the common disk, with no assumptions outside it. -/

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

lemma duhamel_sub (k) (hf : ContinuousOn φ (Icc 0 b)) (hg : ContinuousOn ψ (Icc 0 b))
    (ht : t ∈ Icc 0 b) :
    duhamel k (φ-ψ) t = duhamel k φ t-duhamel k ψ t := by
  rw [duhamel,duhamel,duhamel,← intervalIntegral.integral_sub (kernel_integrable _ hf ht)
    (kernel_integrable _ hg ht)]
  simp only [Pi.sub_apply,mul_sub]

lemma convolve_sub (κ) (hf : RegularAt d r (F d)) (hg : RegularAt d r (G d))
    (ht : t ∈ (life d.η)) (hz : z ∈ patch d r) :
    convolve κ (F-G) d t z = (convolve κ F-convolve κ G) d t z :=
  duhamel_sub _ (hf.time z hz) (hg.time z hz) ht

lemma free_pair_sub (hf : RegularAt d r (F d)) (hg : RegularAt d r (G d))
    (ht : t ∈ (life d.η)) (hz : z ∈ patch d r) :
    pair (free (F-G)) d t z = (pair (free F)-pair (free G)) d t z := by
  rw [← pair_sub]
  simp only [pair,rev,mirror,free,Pi.add_apply,convolve_sub _ hf hg ht hz,
    convolve_sub _ hf hg ht (patch_conj hz)]

lemma solve_sub (a : Data) (hf : RegularAt d r (F d)) (hg : RegularAt d r (G d))
    (hp : RegularAt d r (pair F d)) (hq : RegularAt d r (pair G d))
    (ht : t ∈ (life d.η)) (hz : z ∈ patch d r) :
    solve a (F-G) d t z = (solve a F-solve a G) d t z := by
  have h : radial a (F-G) d t z = (radial a F-radial a G) d t z := by
    rw [radial,pair_sub]
    exact convolve_sub _ hp hq ht hz
  have h₀ : free (F-G) d t z = (free F-free G) d t z := convolve_sub _ hf hg ht hz
  simp only [solve,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,h,h₀,free_pair_sub hf hg ht hz]
  ring

end Picard
end DelayedHopf
