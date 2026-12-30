module

public import HopfSolutions.Proof.TrackVertical

/-! A two-direction derivative test that requires no continuation through the boundary. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Tracks

open Passage Cells

variable {a : Data} {x y s r k c L M C D : ℝ} {v q z : ℂ} {f g : ℂ → ℂ}
variable {i : Channel} {n : ℤ} {d m : ℕ} {u w : Jet} {U V : ℂ → Jet} {S : Set ℂ}
variable {P : Problem}
variable {η χ A E : ℝ} {X : Space} {F : Trace}
variable {b : Coeff} {K : ℝ}
variable {G H : ℂ → Jet} {t : ℝ}
variable {R W R' : ℂ → Jet} {δ J : ℝ}
variable {p u₀ u₁ w₀ w₁ : ℂ} {h : ℂ → ℂ} {ε : ℝ}

def crossPart (v : ℂ) : ℂ →L[ℝ] ℝ := Complex.imCLM - v.im • Complex.reCLM

lemma cross_apply (v w : ℂ) : crossPart v w = w.im - v.im*w.re := rfl

def differential (v A B : ℂ) : ℂ →L[ℝ] ℂ :=
  Complex.reCLM.smulRight A + (crossPart v).smulRight B

lemma differential_apply (v A B w : ℂ) : differential v A B w =
    (w.re:ℂ)*A + (crossPart v w:ℂ)*B := by
  simp [differential,Complex.real_smul]

lemma differential_ray (hv : Slope a v) (A B : ℂ) : differential v A B v = A := by
  simp [differential_apply,cross_apply,hv.1]

lemma differential_vertical (v A B : ℂ) : differential v A B Complex.I = B := by
  simp [differential_apply,cross_apply]

lemma differential_real (v A B : ℂ) :
    differential v A B 1 = A - (v.im:ℂ)*B := by
  simp [differential_apply,cross_apply,sub_eq_add_neg]

lemma cross_bound (ha : a.Valid) (hv : Slope a v) (z : ℂ) :
    |crossPart v z| ≤ 2*‖z‖ := by
  rw [cross_apply]
  apply (abs_sub ..).trans
  rw [abs_mul,two_mul]
  exact add_le_add (Complex.abs_im_le_norm _)
    ((mul_le_of_le_one_left (abs_nonneg _) (hv.2.trans ha.p_lt_one.le)).trans
      (Complex.abs_re_le_norm _))

lemma along_cross (hv : Slope a v) (z w : ℂ) :
    along w v z.re = up (crossPart v (w-z)) z := by
  apply Complex.ext
  · rw [hv.re,up_re]
  rw [along_im,up_im,cross_apply,Complex.sub_im,Complex.sub_re]
  ring

lemma segment_error {F T : ℝ → ℂ} (h : x ≤ y)
    (hd : ∀ r ∈ Icc x y, HasDerivWithinAt F (T r) (Icc x y) r)
    (he : ∀ r ∈ Icc x y, ‖T r-p‖ ≤ ε) :
    ‖F y-F x-((y-x:ℝ):ℂ)*p‖ ≤ ε*(y-x) := by
  have hh (r) (hr : r ∈ Icc x y) :
      HasDerivWithinAt (fun t : ℝ => F t - t*p) (T r-p) (Icc x y) r := by
    simpa using! (hd r hr).sub (((hasDerivAt_id' r).ofReal_comp.mul_const p).hasDerivWithinAt)
  have ht := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hh he (convex_Icc _ _)
    ⟨le_rfl,h⟩ ⟨h,le_rfl⟩
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h)] at ht
  rw [show F y-F x-((y-x:ℝ):ℂ)*p = (F y-y*p) - (F x-x*p) by push_cast; ring]
  exact ht

structure Sides (x : ℝ) (v : ℂ) (S : Set ℂ) (f g h : ℂ → ℂ) (C : ℝ) : Prop where
  nn : 0 ≤ C
  alongCont : ContinuousOn g S
  vertCont : ContinuousOn h S
  alongD : ∀ z ∈ S, ∀ r ∈ Icc x z.re,
    HasDerivWithinAt (fun t => f (along z v t)) (g (along z v r)) (Icc x z.re) r
  vertD : ∀ δ z, z ∈ overlap S δ → ‖f (up δ z)-f z-(δ:ℂ)*h z‖ ≤ C*δ^2

lemma Sides.ordered (hs : Back a x y S) (ha : a.Valid) (hv : Slope a v)
    (hd : Sides x v S f g h C) (hu : u₀ ∈ S) (hw : w₀ ∈ S) (hle : u₀.re ≤ w₀.re)
    (he : 0 < ε) (hc : C * (2*‖w₀-u₀‖) ≤ ε)
    (hg : ∀ r ∈ Icc u₀.re w₀.re, ‖g (along w₀ v r)-p‖ ≤ ε) (hh : ‖h u₀-u₁‖ ≤ ε) :
    ‖f w₀-f u₀-differential v p u₁ (w₀-u₀)‖ ≤ 5*ε*‖w₀-u₀‖ := by
  let δ := crossPart v (w₀-u₀)
  have hu' := (hs.sub hu).1
  have hd' := segment_error (p := p) (F := fun r => f (along w₀ v r))
    (T := fun r => g (along w₀ v r)) hle
    (fun r hr => (hd.alongD w₀ hw r ⟨hu'.trans hr.1,hr.2⟩).mono
      (Icc_subset_Icc hu' le_rfl)) hg
  have hs' := hs.stays hw hv (show u₀.re ∈ Icc x w₀.re from ⟨hu',hle⟩)
  rw [along_cross hv] at hs'
  rw [along_top,along_cross hv] at hd'
  have hb := hd.vertD δ u₀ ⟨hu,hs'⟩
  have hδ : |δ| ≤ 2*‖w₀-u₀‖ := cross_bound ha hv _
  have hm := mul_le_mul_of_nonneg_left hδ hd.nn
  have hz : w₀.re-u₀.re ≤ ‖w₀-u₀‖ := by simpa using Complex.re_le_norm (w₀-u₀)
  have hm' : C*δ^2 ≤ ε*(2*‖w₀-u₀‖) := by
    rw [← sq_abs δ,sq,← mul_assoc]
    exact mul_le_mul (hm.trans hc) hδ (abs_nonneg _) he.le
  have ht : ‖(δ:ℂ)*(h u₀-u₁)‖ ≤ 2*‖w₀-u₀‖*ε := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul hδ hh (norm_nonneg _) (by positivity)
  have hi := bound_three hd' hb ht
  rw [differential_apply,Complex.sub_re]
  apply le_trans _ (hi.trans (by linarith [mul_le_mul_of_nonneg_left hz he.le]))
  apply le_of_eq
  congr 1
  unfold δ
  ring

end Tracks
end DelayedHopf
