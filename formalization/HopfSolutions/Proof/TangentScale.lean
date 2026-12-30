module

public import HopfSolutions.Proof.LateWeight

/-! Comparison of the common contour envelope with carrier growth at and before the cut. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Late


open Contour DiskFlow Initial
variable {a : Data} {η B e H : ℝ} {z t : ℂ}

lemma B_mul (a : Data) : a.c*a.M = a.B := rfl

lemma crossing (a : Data) (η B : ℝ) (t : ℂ) (he : 0 < η) :
    r a (sectionTime a η t) - (slow a η B-a.p) = η^3*(phase a t-B) := by
  rw [r,section_re,section_im _ he]
  unfold slow phase
  ring

lemma tangent_lower (ha : a.Valid) (he : 0 < η)
    (hb : Opening a η (slow a η B)) (hs : |slow a η B-a.p-a.B*η| ≤ H*η^2) (t : ℂ) :
    a.M*(phase a t-B) - H^2/(2*a.c) ≤
      exponent a η (slow a η B) (price a) (sectionTime a η t) := by
  have hc := ha.c_pos
  have hw := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at hw
  have hp := mul_nonneg (price_pos ha).le (delta_nonneg ha he (slow a η B) (sectionTime a η t))
  rw [exponent]
  apply le_add_of_le_of_nonneg _ (div_nonneg hp (sq_nonneg η))
  rw [phi_base ha hb he,φ,eps]
  let v := r a (sectionTime a η t)
  have hh : a.B*η*(η^3*(phase a t-B)) ≤ a.B*η*(max v 0 - (slow a η B-a.p)) :=
    mul_le_mul_of_nonneg_left ((crossing a η B t he).symm.le.trans
      (sub_le_sub (le_max_left v 0) le_rfl)) (mul_pos ha.B_pos he).le
  have hy := sq_nonneg (max v 0 - a.B*η)
  change a.M * _ - _ ≤ (max v 0 ^ 2 / (2*a.c) - _)/η^4
  field_simp
  rw [Data.B] at hh hw hy
  linarith only [hw,hh,hy]

lemma tangent_upper (ha : a.Valid) (he : 0 < η)
    (hb : Opening a η (slow a η B))
    (hs : |r a (sectionTime a η t)-a.B*η| ≤ H*η^2) :
    (φ a (sectionTime a η t)-φ a (slow a η B))/eps η ≤
      a.M*(phase a t-B)+H^2/(2*a.c) := by
  have hc := ha.c_pos
  have hw := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at hw
  let v := r a (sectionTime a η t)
  have hv : max v 0 ^ 2 ≤ v^2 := by
    rcases le_total 0 v with h|h
    · rw [max_eq_left h]
    rw [max_eq_right h,zero_pow (by decide)]
    exact sq_nonneg _
  have hh : a.B*η*(v - (slow a η B-a.p)) = a.B*η*(η^3*(phase a t-B)) :=
    congrArg (a.B*η*·) (crossing a η B t he)
  have hy := sq_nonneg (slow a η B-a.p - a.B*η)
  rw [phi_base ha hb he,φ,eps]
  change (max v 0 ^ 2 / (2*a.c) - _)/η^4 ≤ _
  change (v-a.B*η)^2 ≤ _ at hw
  field_simp
  rw [Data.B] at hh hw hy
  linarith only [hw,hv,hh,hy]


def minSize (a : Data) (B H : ℝ) := Real.exp (a.M*B+H^2/(2*a.c))
def maxSize (a : Data) (B H : ℝ) := Real.exp
  ((H+B+1)^2/(2*a.c) + price a*(2*(B+1)))

lemma scale_lower (ha : a.Valid) (he : 0 < η)
    (hb : Opening a η (slow a η B)) (hs : |slow a η B-a.p-a.B*η| ≤ H*η^2) (t : ℂ) :
    Real.sqrt η*W a t ≤ minSize a B H * F a η (slow a η B) (sectionTime a η t) := by
  rw [minSize,F,scale,mul_left_comm (Real.exp _),W,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  rw [Real.exp_le_exp]
  rw [← show phase a t = t.re+a.p*|t.im| from rfl]
  linarith only [tangent_lower ha he hb hs t]

lemma scale_upper (ha : a.Valid) (hB : 0 < B) (he : η ∈ Ioc 0 1)
    (hb : Opening a η (slow a η B)) (hs : |slow a η B-a.p-a.B*η| ≤ H*η^2)
    (ht : t ∈ region a η B e) (h₁ : η*‖t‖ ≤ 1)
    (hz : sectionTime a η t ∈ slab a η B e) :
    F a η (slow a η B) (sectionTime a η t) ≤ maxSize a B H * (Real.sqrt η*W a t) := by
  have he' := he.1
  have h₂ : η*(B-t.re) ≤ B+1 := by
    linarith only [mul_le_mul_of_nonneg_left
      ((neg_le_abs t.re).trans (Complex.abs_re_le_norm t)) he'.le,h₁,
      mul_le_of_le_one_left hB.le he.2]
  have h₃ : |r a (sectionTime a η t)-a.B*η| ≤ (H+B+1)*η^2 := by
    obtain ⟨hp,_,hq⟩ := bounds ha ht
    have hx := mul_le_mul_of_nonneg_right h₂ (sq_nonneg η)
    obtain ⟨hh,hy⟩ := abs_le.mp hs
    have h4 := mul_le_mul_of_nonneg_left hp (pow_pos he' 3).le
    have h5 := mul_le_mul_of_nonneg_left hq (pow_pos he' 3).le
    exact abs_le.mpr ⟨by linarith only [hx,h4,hh,crossing a η B t he'],
      by linarith only [h5,hy,crossing a η B t he',sq_nonneg η,
        mul_nonneg hB.le (sq_nonneg η)]⟩
  have h₄ : deltaNu a η (slow a η B) (sectionTime a η t) ≤ 2*(B+1)*η^2 := by
    apply ((min_le_left ..).trans (nu_roof ha hb.toApex hz)).trans
    rw [section_re]
    unfold slow
    linarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg η)]
  have h₅ : price a * deltaNu a η (slow a η B) (sectionTime a η t) / η^2 ≤
      price a * (2*(B+1)) := by
    rw [div_le_iff₀ (pow_pos he' _),mul_assoc]
    exact mul_le_mul_of_nonneg_left h₄ (price_pos ha).le
  rw [maxSize,F,scale,mul_left_comm (Real.exp _),W,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  rw [Real.exp_le_exp,exponent]
  rw [← show phase a t = t.re+a.p*|t.im| from rfl]
  linarith only [tangent_upper ha he' hb h₃,h₅,mul_pos ha.M_pos hB]

end Late
end DelayedHopf
