module

public import HopfSolutions.Proof.Basic

/-! Backward characteristics retain the entire closed triangle, including the vertex. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Passage

variable {a : Data} {b : Setup} {B η χ χ₀ x y s r : ℝ} {F : Frame} {X : Space} {z v : ℂ}

def Slope (a : Data) (v : ℂ) := v.re = 1 ∧ |v.im| ≤ a.p

lemma one_slope (ha : a.Valid) : Slope a 1 := by
  simp [Slope,ha.p_pos.le]

lemma velocity_slope (ha : a.Valid) (i : Channel) (n : ℤ) : Slope a (velocity a i n) := by
  by_cases h : n = 0
  · cases i <;> simp [Slope,velocity,h,Channel.coeff,abs_of_pos ha.p_pos]
  simpa [velocity,h] using one_slope ha

lemma Slope.bound (hv : Slope a v) (ha : a.Valid) : ‖v‖ ≤ 2 := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [hv.1,abs_one]
  linarith [hv.2,ha.p_lt_one]

lemma Slope.ne (hv : Slope a v) : v ≠ 0 := by
  rintro rfl
  simpa using hv.1

lemma Slope.re (hv : Slope a v) (z : ℂ) (x : ℝ) : (along z v x).re = x := by
  simp [along,hv.1]

lemma along_im (z v : ℂ) (x : ℝ) : (along z v x).im = z.im + (x-z.re)*v.im := by
  simp [along]

@[simp] lemma along_top (z v : ℂ) : along z v z.re = z := by simp [along]

lemma along_deriv (z v : ℂ) (x : ℝ) : HasDerivAt (along z v) v x := by
  unfold along
  simpa using
    ((((hasDerivAt_id' x).sub_const z.re).ofReal_comp.mul_const v).const_add z)

lemma Slope.along_along (hv : Slope a v) (z : ℂ) (s r : ℝ) :
    along (along z v s) v r = along z v r := by
  rw [along, hv.re]
  unfold along
  push_cast
  ring

lemma Slope.back (hv : Slope a v) (hz : z ∈ triangle a x y) (hr : r ∈ Icc x z.re) :
    along z v r ∈ triangle a x y := by
  unfold triangle
  simp only [mem_ofPred_eq,hv.re,along_im]
  refine ⟨hr.1,hr.2.trans hz.2.1,(abs_add_le ..).trans ?_⟩
  rw [abs_mul,abs_of_nonpos (sub_nonpos.mpr hr.2)]
  linarith [hz.2.2,mul_le_mul_of_nonneg_left hv.2 (sub_nonneg.mpr hr.2)]

lemma axis (ha : a.Valid) (hr : r ∈ Icc x y) : (r:ℂ) ∈ triangle a x y := by
  refine ⟨hr.1,hr.2,?_⟩
  simpa using mul_nonneg ha.p_pos.le (sub_nonneg.mpr hr.2)

lemma mirror (hz : z ∈ triangle a x y) : conj z ∈ triangle a x y := by
  simpa [triangle] using hz

lemma convex_triangle (a : Data) (x y : ℝ) : Convex ℝ (triangle a x y) := by
  intro z hz w hw u v hu hv h
  simp only [triangle,mem_ofPred_eq,Complex.add_re,Complex.smul_re,Complex.add_im,
    Complex.smul_im,smul_eq_mul]
  refine ⟨?_,?_,(abs_add_le ..).trans ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hz.1 hu,mul_le_mul_of_nonneg_left hw.1 hv,
      congrArg (· * x) h]
  · nlinarith [mul_le_mul_of_nonneg_left hz.2.1 hu,mul_le_mul_of_nonneg_left hw.2.1 hv,
      congrArg (· * y) h]
  rw [abs_mul,abs_mul,abs_of_nonneg hu,abs_of_nonneg hv]
  linarith [mul_le_mul_of_nonneg_left hz.2.2 hu,mul_le_mul_of_nonneg_left hw.2.2 hv,
    congrArg (· * (a.p*y)) h]

lemma compact_triangle (ha : a.Valid) (x y : ℝ) : IsCompact (triangle a x y) := by
  apply (isCompact_closedBall (0:ℂ) (|x|+|y|+a.p*(y-x))).of_isClosed_subset
  · exact (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
        (isClosed_le Complex.continuous_im.abs (continuous_const.mul
          (continuous_const.sub Complex.continuous_re))))
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (Complex.norm_le_abs_re_add_abs_im z).trans
  have hu : |z.re| ≤ |x|+|y| := abs_le.mpr ⟨by linarith [neg_le_abs x,hz.1,abs_nonneg y],
    by linarith [le_abs_self y,hz.2.1,abs_nonneg x]⟩
  exact add_le_add hu (hz.2.2.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hz.1 _) ha.p_pos.le))

end Passage
end DelayedHopf
