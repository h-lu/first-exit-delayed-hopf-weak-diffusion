module

public import HopfSolutions.Proof.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! A coordinate for the inverse in §3.1. After w = J sinh²(z/2)/D² the defining function is a positive multiple of sinh z − z. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Hyperbolic


def f (z : ℂ) := Complex.sinh z - z

def ratio (z : ℂ) := Real.cosh z.re * Real.sinc z.im

def U : Set ℂ := {z | 0 < z.re ∧ |z.im| < π ∧ 1 < ratio z}
def V : Set ℂ := {z | 0 ≤ z.re ∧ |z.im| ≤ π ∧ 1 ≤ ratio z}

lemma ratio_cont : Continuous ratio :=
  (Real.continuous_cosh.comp Complex.continuous_re).mul
    (Real.continuous_sinc.comp Complex.continuous_im)

lemma open_U : IsOpen U :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_im.abs continuous_const).inter
      (isOpen_lt continuous_const ratio_cont))

lemma closed_V : IsClosed V :=
  (isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le Complex.continuous_im.abs continuous_const).inter
      (isClosed_le continuous_const ratio_cont))

lemma subset_V : U ⊆ V := fun _ h => ⟨h.1.le,h.2.1.le,h.2.2.le⟩

lemma conj_mem {z : ℂ} (h : z ∈ U) : conj z ∈ U := by
  simpa only [U,mem_ofPred_eq,Complex.conj_re,Complex.conj_im,abs_neg,ratio,Real.sinc_neg]
    using h

lemma real_mem {x : ℝ} (hx : 0 < x) : (x:ℂ) ∈ U := by
  simp [U,ratio,Real.sinc_zero,Real.pi_pos,hx,Real.one_lt_cosh.mpr hx.ne']

lemma cont : Continuous f := Complex.continuous_sinh.sub continuous_id

lemma deriv (z : ℂ) : HasStrictDerivAt f (Complex.cosh z - 1) z :=
  (Complex.hasStrictDerivAt_sinh z).sub (hasStrictDerivAt_id z)

lemma f_conj (z : ℂ) : f (conj z) = conj (f z) := by simp [f,Complex.sinh_conj]

lemma sinh_parts (z : ℂ) : Complex.sinh z =
    (Real.sinh z.re : ℂ) * Real.cos z.im + Real.cosh z.re * (Real.sin z.im * Complex.I) := by
  conv_lhs => rw [← Complex.re_add_im z,Complex.sinh_add,Complex.sinh_mul_I,Complex.cosh_mul_I]
  push_cast
  rfl

lemma cosh_parts (z : ℂ) : Complex.cosh z =
    (Real.cosh z.re : ℂ) * Real.cos z.im + Real.sinh z.re * (Real.sin z.im * Complex.I) := by
  conv_lhs => rw [← Complex.re_add_im z,Complex.cosh_add,Complex.sinh_mul_I,Complex.cosh_mul_I]
  push_cast
  rfl

lemma f_re (z : ℂ) : (f z).re = Real.sinh z.re * Real.cos z.im - z.re := by
  rw [f,sinh_parts]
  simp [-Complex.ofReal_sinh,-Complex.ofReal_cosh,-Complex.ofReal_sin,-Complex.ofReal_cos]

lemma f_im (z : ℂ) : (f z).im = z.im * (ratio z - 1) := by
  rw [f,sinh_parts,ratio]
  have hu : Real.sinc z.im * z.im = Real.sin z.im := by
    by_cases he : z.im = 0
    · simp [he]
    · rw [Real.sinc_of_ne_zero he,div_mul_cancel₀ _ he]
  simp [-Complex.ofReal_sinh,-Complex.ofReal_cosh,-Complex.ofReal_sin,-Complex.ofReal_cos]
  linear_combination -(Real.cosh z.re) * hu

lemma slope_im (z : ℂ) :
    (Complex.cosh z - 1).im = Real.sinh z.re * Real.sin z.im := by
  rw [cosh_parts]
  simp [-Complex.ofReal_sinh,-Complex.ofReal_cosh,-Complex.ofReal_sin,-Complex.ofReal_cos]

lemma derivative_ne {z : ℂ} (h : z ∈ U) : Complex.cosh z - 1 ≠ 0 := by
  intro he
  have him := congrArg Complex.im he
  rw [slope_im,Complex.zero_im] at him
  have hsin := (mul_eq_zero.mp him).resolve_left (Real.sinh_pos_iff.mpr h.1).ne'
  have hz : z.im = 0 := by
    by_contra hn
    have hs := Real.sinc_pos h.2.1
    rw [Real.sinc_of_ne_zero hn,hsin,zero_div] at hs
    exact lt_irrefl _ hs
  have he' := congrArg Complex.re he
  rw [cosh_parts,hz] at he'
  simp at he'
  linarith [Real.one_lt_cosh.mpr h.1.ne']

lemma maps : MapsTo f U Complex.slitPlane := by
  intro z hz
  apply Complex.mem_slitPlane_iff.mpr
  by_cases he : z.im = 0
  · left
    rw [f_re,he,Real.cos_zero,mul_one]
    exact sub_pos.mpr (Real.self_lt_sinh_iff.mpr hz.1)
  · right
    rw [f_im]
    exact mul_ne_zero he (sub_pos.mpr hz.2.2).ne'

end Hyperbolic
end DelayedHopf
