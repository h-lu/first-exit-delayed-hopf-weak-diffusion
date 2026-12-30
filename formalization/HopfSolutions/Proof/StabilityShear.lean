module

public import HopfSolutions.Proof.PicardNeighborhood

/-! A real-linear phase change that maps the cubic direction to the real axis. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Stability

open DampingEnergy LocalPDE Persist Picard
variable {a : Data} {η χ s t r R x y z v δ ε A B C D H K M P c p q b m j T : ℝ}
variable {u : Trajectory} {X : Space}
variable {w w' V V' g h e k Z W ξ ζ ω β : ℂ}
variable {U U' Y Y' F F' G G' : ℝ → ℝ → ℂ} {f g₀ h₀ : ℝ → ℂ}

def shear (χ : ℝ) (z : ℂ) := z - Complex.I*χ*z.re

lemma shear_add (χ : ℝ) (w z : ℂ) : shear χ (w+z) = shear χ w+shear χ z := by
  simp only [shear,Complex.add_re,Complex.ofReal_add]
  ring

lemma shear_sub (χ : ℝ) (w z : ℂ) : shear χ (w-z) = shear χ w-shear χ z := by
  simp only [shear,Complex.sub_re,Complex.ofReal_sub]
  ring

lemma shear_smul (χ r : ℝ) (z : ℂ) : shear χ (r • z) = r • shear χ z := by
  simp only [shear,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,Complex.ofReal_mul]
  ring

lemma shear_real (χ r : ℝ) (z : ℂ) : shear χ ((r:ℂ)*z) = (r:ℂ)*shear χ z :=
  shear_smul χ r z

lemma shear_re (χ : ℝ) (z : ℂ) : (shear χ z).re = z.re := by simp [shear]

lemma shear_beta (χ : ℝ) : shear χ (beta χ) = 1 := by simp [shear,beta]

lemma shear_one (χ : ℝ) (z : ℂ) : dot (shear χ z) 1 = z.re := by
  rw [dot,real_inner_eq_re_inner ℂ,RCLike.inner_apply]
  simp [shear_re]

lemma shear_flip (χ : ℝ) (z : ℂ) : shear (-χ) (shear χ z) = z := by
  rw [shear, shear_re]
  unfold shear
  push_cast
  ring

end Stability
end DelayedHopf
