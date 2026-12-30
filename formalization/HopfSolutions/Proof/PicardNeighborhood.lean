module

public import HopfSolutions.Proof.PicardAssemble

/-! Uniform reference profiles at all centers in the initial real neighborhood. -/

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
variable {Y Z : ℝ → ℝ → ℂ}

def Provided (a : Data) (η χ : ℝ) (u : Trajectory) (x s B : ℝ) : Prop :=
  ∀ y : ℝ, |y-x| ≤ η/4 → ∃ Y Z, Reference a η χ u y s B Y Z

theorem neighborhood (ha : a.Valid) (hA : 0 < A) (hK : 0 < K) :
    ∃ B ≥ (1:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ χ u x s D H,
      Ground a η χ u x s A K D H → Provided a η χ u x s B := by
  obtain ⟨B,hB,h⟩ := on_sheets ha hA hK
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with η hi χ u x s D H h₀ y hy
  obtain ⟨f,hf⟩ := h₀.sheets y hy
  exact hi _ _ _ _ _ h₀.phase h₀.drift hf

lemma Reference.close (h : Reference a η χ u X s B Y Z) (he : η ∈ Ioc 0 1)
    (hB : 0 < B) (ht : t ∈ life η) (hx : |x| ≤ reach η) :
    ‖Y t x-turn χ (plateau a η) t*u s (X+(x:Space))‖ ≤ 2*B*√η := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (turn χ (plateau a η) t*Y 0 x) _).trans
  rw [← mul_sub,norm_mul,turn_norm,one_mul,norm_sub_rev (Y 0 x),two_mul B,add_mul B]
  have hi : η^16 ≤ √η := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge he.1 he.2 (by norm_num)
  exact add_le_add (h.rotation _ ht _ hx) ((h.initial _ hx).trans (mul_le_mul_of_nonneg_left hi hB.le))

end Picard
end DelayedHopf
