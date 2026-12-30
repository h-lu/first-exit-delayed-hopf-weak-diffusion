module

public import HopfSolutions.Proof.TriangleHeight
public import HopfSolutions.Proof.TriangleRay

/-! Quantitative distance to the shifted singularities throughout the closed domain. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Passage

variable {a : Data} {b : Setup} {B η χ χ₀ x y s r : ℝ} {F : Frame} {X : Space} {z v : ℂ}

def gapUp (a : Data) (x : ℝ) (z : ℂ) := (x:ℂ) + Complex.I * a.Y - z

lemma upper_re (a : Data) (x : ℝ) (z : ℂ) : (gapUp a x z).re = x-z.re := by simp [gapUp]
lemma upper_im (a : Data) (x : ℝ) (z : ℂ) : (gapUp a x z).im = a.Y-z.im := by simp [gapUp]

lemma lower_eq (a : Data) (x : ℝ) (z : ℂ) :
    (x:ℂ) - Complex.I * a.Y - z = conj (gapUp a x (conj z)) := by
  simp [gapUp,sub_eq_add_neg]

lemma projected (a : Data) (z : ℂ) : (a.Λ*z).re = a.p*z.re + z.im := by
  simp [Data.Λ]

lemma projected_bound (ha : a.Valid) (z : ℂ) : (a.Λ*z).re ≤ 2*‖z‖ := by
  rw [projected]
  have hr := mul_le_mul_of_nonneg_left (Complex.re_le_norm z) ha.p_pos.le
  linarith [mul_le_of_le_one_left (norm_nonneg z) ha.p_lt_one.le,Complex.im_le_norm z]

lemma cone_slit (ha : a.Valid) (hz : z ≠ 0) (hu : 0 ≤ (a.Λ*z).re) :
    z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases h : z.im = 0
  · left
    rw [projected,h,add_zero] at hu
    exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right hu ha.p_pos)
      (fun h₁ => hz (Complex.ext h₁.symm h))
  exact Or.inr h

namespace Shape
variable (hs : Shape a b η B F)
include hs

lemma clearance (hz : z ∈ triangle a F.left F.right) :
    b.Kstar*η ≤ (a.Λ * gapUp a (pole a b η F) z).re := by
  rw [projected,upper_re,upper_im,pole,mul_sub,mul_sub,mul_div_cancel₀ _ hs.valid.p_pos.ne']
  linarith [le_abs_self z.im,hz.2.2]

lemma separation (hz : z ∈ triangle a F.left F.right) :
    b.Kstar*η / 2 ≤ ‖gapUp a (pole a b η F) z‖ := by
  linarith [hs.clearance hz,projected_bound hs.valid (gapUp a (pole a b η F) z)]

lemma dist_lower (hz : z ∈ triangle a F.left F.right) :
    b.Kstar*η / 2 ≤ F.dist a z := by
  unfold Frame.dist
  cases he : F.center with
  | none => dsimp; linarith [hs.budget.2.1]
  | some T =>
    rw [hs.center T he]
    refine le_min (by linarith [hs.budget.2.1]) (le_min (hs.separation hz) ?_)
    rw [lower_eq,Complex.norm_conj]
    exact hs.separation (mirror hz)

lemma dist_eta (hk : 2 ≤ b.Kstar) (hz : z ∈ triangle a F.left F.right) :
    η ≤ F.dist a z := by
  exact le_trans (by nlinarith [hs.pos] : η ≤ b.Kstar*η/2) (hs.dist_lower hz)

lemma upper_slit (hz : z ∈ triangle a F.left F.right) :
    gapUp a (pole a b η F) z ∈ Complex.slitPlane :=
  cone_slit hs.valid (norm_pos_iff.mp ((half_pos hs.budget.1).trans_le (hs.separation hz)))
    (hs.budget.1.le.trans (hs.clearance hz))

end Shape

lemma dist_cap (F : Frame) (a : Data) (z : ℂ) : F.dist a z ≤ 1 := by
  unfold Frame.dist
  cases F.center
  · exact le_rfl
  · exact min_le_left ..

lemma dist_conj (F : Frame) (a : Data) (z : ℂ) : F.dist a (conj z) = F.dist a z := by
  unfold Frame.dist
  cases F.center with
  | none => rfl
  | some T =>
    dsimp only
    rw [lower_eq,lower_eq,starRingEnd_self_apply,Complex.norm_conj,Complex.norm_conj]
    exact congrArg (min 1) (min_comm ..)

end Passage
end DelayedHopf
