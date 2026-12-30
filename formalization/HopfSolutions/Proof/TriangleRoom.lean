module

public import HopfSolutions.Proof.TriangleRadius

/-! Uniform room for taking the Taylor projection on a smaller disk. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Passage

variable {a : Data} {b : Setup} {B η χ χ₀ x y s r : ℝ} {F : Frame} {X : Space} {z v : ℂ}

def span (a : Data) := 3 + a.Y / a.p
lemma span_pos (ha : a.Valid) : 0 < span a := by
  have := ha.Y_pos
  have := ha.p_pos
  unfold span; positivity

namespace Shape
variable (hs : Shape a b η B F)
include hs

lemma dist_pos (hz : z ∈ triangle a F.left F.right) : 0 < F.dist a z :=
  (half_pos hs.budget.1).trans_le (hs.dist_lower hz)

lemma pole_dist (hz : z ∈ triangle a F.left F.right) :
    max (pole a b η F - z.re) 0 ≤ 2*F.dist a z := by
  refine max_le ?_ (by have := hs.dist_pos hz; positivity)
  have hv : pole a b η F - z.re ≤ 2 := by linarith [hz.1,(lt_min_iff.mp hs.upper).1]
  unfold Frame.dist
  cases h : F.center with
  | none => dsimp; linarith
  | some T =>
    dsimp only
    rw [hs.center T h,lower_eq,Complex.norm_conj]
    have h₁ := Complex.re_le_norm (gapUp a (pole a b η F) z)
    have h₂ := Complex.re_le_norm (gapUp a (pole a b η F) (conj z))
    rw [upper_re] at h₁
    rw [upper_re,Complex.conj_re] at h₂
    rw [mul_min_of_nonneg _ _ zero_le_two,mul_min_of_nonneg _ _ zero_le_two]
    exact le_min (by linarith) (le_min (h₁.trans (le_mul_of_one_le_left (norm_nonneg _) one_le_two))
      (by linarith [norm_nonneg (gapUp a (pole a b η F) (conj z))]))

lemma radius_bound (hr : 0 < b.Rstar) (hk : 0 ≤ b.κ) (hz : z ∈ triangle a F.left F.right) :
    F.rad b η z.re ≤ b.Rstar*η*span a + b.κ*(2:ℝ)^(5/4:ℝ)*(F.dist a z)^(5/4:ℝ) := by
  have hh := hs.pole_dist hz
  have he := hs.pos
  have hv := hs.dist_pos hz
  unfold Frame.rad
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (by unfold span; linarith [hs.width.2,hz.1]) (by positivity)
  cases h : F.center with
  | none => dsimp; positivity
  | some T =>
    rw [hs.center T h,mul_assoc,← Real.mul_rpow zero_le_two hv.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_max_right ..) hh (by norm_num)) hk

lemma radius_room (hr : 0 < b.Rstar) (hk : 0 ≤ b.κ) (hz : z ∈ triangle a F.left F.right) :
    F.rad b η z.re ≤ (2*b.Rstar*span a/b.Kstar + b.κ*2^(5/4:ℝ))*F.dist a z := by
  have hp := hs.dist_pos hz
  have hK := zero_lt_one.trans hs.scale
  apply (hs.radius_bound hr hk hz).trans
  rw [add_mul,div_mul_eq_mul_div]
  apply add_le_add
  · rw [le_div_iff₀ hK]
    have hv := mul_le_mul_of_nonneg_left (hs.dist_lower hz)
      (mul_pos hr (span_pos hs.valid)).le
    linarith
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_le_one hp.le
    (dist_cap ..) (by norm_num)) (by positivity)
end Shape

lemma degree_upper (hC : 1 < b.Cstar) (hp : 0 < η) (hh : η ≤ 1) :
    (bigDegree b η:ℝ)*η ≤ b.Cstar+1 := by
  have he := Nat.ceil_lt_add_one (div_pos (zero_lt_one.trans hC) hp).le
  have hu := mul_lt_mul_of_pos_right he hp
  rw [add_mul,div_mul_cancel₀ _ hp.ne'] at hu
  unfold bigDegree
  linarith

lemma degree_lower (b : Setup) (hp : 0 < η) : b.Cstar ≤ (bigDegree b η:ℝ)*η :=
  (div_le_iff₀ hp).mp (Nat.le_ceil _)

end Passage
end DelayedHopf
