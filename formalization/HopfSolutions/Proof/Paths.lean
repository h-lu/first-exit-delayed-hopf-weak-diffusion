module

public import HopfSolutions.Proof.Wedge

/-! Straight paths from the fixed junction x = −1. The entry leg has slope bounded by ℓ. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Contour


variable {a : Data} {b e α l : ℝ} {z : ℂ}

def reach (z : ℂ) := max (z.re+1) 0

lemma reach_nonneg (z : ℂ) : 0 ≤ reach z := le_max_right ..

lemma reach_left (z : ℂ) (α : ℝ) : (back z α (reach z)).re ≤ -1 := by
  rw [back_re]
  linarith [show z.re+1 ≤ reach z from le_max_left ..]

lemma back_abs (z : ℂ) (hl : 0 ≤ l) : |(back z α l).im| ≤ |z.im| + l*|α| := by
  rw [back_im]
  simpa only [abs_mul,abs_of_nonneg hl] using abs_add_le z.im (l*α)

lemma reach_mem (ha : a.Valid) (hb : Apex a b) (hz : z ∈ wedge a b e)
    (hα : |α| ≤ a.q) (hl : l ∈ Icc 0 (reach z)) : back z α l ∈ wedge a b e := by
  rcases le_total z.re (-1) with hn|hn
  · have hx : l = 0 := by
      have hh := hl.2
      rw [reach,max_eq_right (by linarith : z.re+1 ≤ 0)] at hh
      exact le_antisymm hh hl.1
    simpa [hx,back] using hz
  have ht := hl.2
  rw [reach,max_eq_left (by linarith : 0 ≤ z.re+1)] at ht
  have hy : |(back z α l).im| ≤ a.q*(b-(back z α l).re) := by
    apply (back_abs z hl.1).trans
    rw [back_re]
    linarith only [hz.2.2,mul_le_mul_of_nonneg_left hα hl.1]
  have hu : -1 ≤ (back z α l).re := by rw [back_re]; linarith
  refine ⟨by rw [back_re]; linarith [hz.1,hl.1],hy.trans ?_,hy⟩
  have he : ell a b * (a.T-1) = a.q*(b+1) :=
    div_mul_cancel₀ _ (sub_pos.mpr ha.one_lt_T).ne'
  calc
    _ ≤ a.q*(b+1) := mul_le_mul_of_nonneg_left (by linarith) (q_pos ha).le
    _ = _ := he.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (hb.left ha).le

lemma entry_slope (ha : a.Valid) (hb : Apex a b) (hz : z ∈ wedge a b e) :
    ∃ t : ℝ, |t| ≤ ell a b ∧ back z t (z.re+a.T) = -(a.T:ℂ) ∧
      ∀ s ∈ Icc 0 (z.re+a.T), back z t s ∈ wedge a b e := by
  have hs : 0 ≤ z.re+a.T := by linarith [(wedge_time ha hb hz).1]
  obtain ⟨t,ht,h⟩ : ∃ t : ℝ, |t| ≤ ell a b ∧ z.im=-(z.re+a.T)*t := by
    rcases hs.eq_or_lt with hu|hu
    · have hy := hz.2.1
      rw [← hu,mul_zero] at hy
      exact ⟨0,by rw [abs_zero]; exact (hb.left ha).le,by simpa using (abs_nonpos_iff.mp hy)⟩
    · refine ⟨-z.im/(z.re+a.T),?_,by field_simp⟩
      rw [abs_div,abs_neg,abs_of_pos hu,div_le_iff₀ hu]
      exact hz.2.1
  refine ⟨t,ht,Complex.ext (by simp) (by simp; linarith),?_⟩
  intro s hs'
  have hq : |t| ≤ a.q := ht.trans (by linarith [hb.slope,ha.p_pos,ha.p_lt_q])
  refine ⟨by rw [back_re]; linarith [hz.1,hs'.1],?_,?_⟩
  · rw [back_re,back_im,h,show -(z.re+a.T)*t+s*t = -(z.re-s+a.T)*t by ring,
      abs_mul,abs_neg,abs_of_nonneg (by linarith [hs'.2] : 0 ≤ z.re-s+a.T),mul_comm]
    exact mul_le_mul_of_nonneg_right ht (by linarith [hs'.2])
  · apply (back_abs z hs'.1).trans
    rw [back_re]
    linarith only [hz.2.2,mul_le_mul_of_nonneg_left hq hs'.1]

lemma entry_rate (ha : a.Valid) (hb : Apex a b) (hz : z ∈ wedge a b e)
    (hx : z.re ≤ -1) (hα : |α| ≤ ell a b) {ω : ℝ} (ho : ω ≤ 1) :
    U a ω z-α*V ω z ≤ -(1/2) := by
  have hv : |V ω z| ≤ 1+a.q*(b+1)+(1-ω) := by
    have hy := abs_le.mp (wedge_roof ha hb hz)
    unfold V
    exact abs_le.mpr ⟨by linarith [hy.2],by linarith [hy.1]⟩
  have hf : -(α*V ω z) ≤ ell a b * (1+a.q*(b+1)+(1-ω)) := (neg_le_abs _).trans (by
    rw [abs_mul]
    exact mul_le_mul hα hv (abs_nonneg _) (hb.left ha).le)
  unfold U
  linarith only [hx,hf,hb.start,mul_le_mul_of_nonneg_right
    (show ell a b ≤ a.p by linarith [hb.slope,ha.p_pos]) (sub_nonneg.mpr ho)]

lemma entry_gain (ha : a.Valid) (hb : Apex a b) (hz : z ∈ wedge a b e)
    (hx : z.re ≤ -1) (hα : |α| ≤ ell a b) {ω : ℝ} (ho : ω ≤ 1) (hl : 0 ≤ l) :
    G a ω z-G a ω (back z α l) ≤ -(l/2) := by
  have hm : 0 ≤ 1-α^2 := by nlinarith [sq_abs α,abs_nonneg α,hb.slope,ha.p_lt_one]
  rw [G,G,Ut,Vt]
  linarith only [mul_le_mul_of_nonneg_right (entry_rate ha hb hz hx hα ho) hl,
    mul_nonneg hm (sq_nonneg l)]

end Contour
end DelayedHopf
