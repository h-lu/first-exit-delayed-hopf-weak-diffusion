module

public import HopfSolutions.Proof.AxisMatch
public import HopfSolutions.Proof.TriSpectrum

/-! The carrier-time region between the early cut and the required section. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Late


open Contour Initial DiskFlow
variable {a : Data} {η B e l x α : ℝ} {z t : ℂ}

def time (a : Data) (η : ℝ) (z : ℂ) := (z-s₀ a η)/(η:ℂ)^3

def slab (a : Data) (η B e : ℝ) := wedge a (slow a η B) (slow a η e)

def region (a : Data) (η B e : ℝ) :=
  {t : ℂ | cut a η ≤ t.re ∧ t.re ≤ e ∧ |t.im| ≤ a.q*(B-t.re)}

lemma region_conj (ht : t ∈ region a η B e) : conj t ∈ region a η B e := by
  simpa [region] using ht

lemma time_section (a : Data) (he : 0 < η) (t : ℂ) :
    time a η (sectionTime a η t) = t := by
  rw [time,sectionTime,add_sub_cancel_left,mul_div_cancel_left₀ _
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr he.ne'))]

lemma section_time (a : Data) (he : 0 < η) (z : ℂ) :
    sectionTime a η (time a η z) = z := by
  rw [time,sectionTime,mul_div_cancel₀ _ (pow_ne_zero _
    (Complex.ofReal_ne_zero.mpr he.ne')),add_sub_cancel]

lemma section_conj (a : Data) (η : ℝ) (t : ℂ) :
    sectionTime a η (conj t) = conj (sectionTime a η t) := by simp [sectionTime]

lemma section_re (a : Data) (η : ℝ) (t : ℂ) :
    (sectionTime a η t).re = slow a η t.re := by
  rw [sectionTime,← Complex.ofReal_pow]
  simp [slow,-Complex.ofReal_pow]

lemma section_im (a : Data) (he : 0 < η) (t : ℂ) :
    |(sectionTime a η t).im| = η^3 * |t.im| := by
  rw [sectionTime,← Complex.ofReal_pow]
  simp [abs_mul,abs_of_pos he,-Complex.ofReal_pow]

lemma slow_iff (a : Data) (he : 0 < η) {x y : ℝ} :
    slow a η x ≤ slow a η y ↔ x ≤ y := by
  simp only [slow,add_le_add_iff_left,mul_le_mul_iff_right₀ (pow_pos he 3)]

lemma in_slab (he : 0 < η) :
    sectionTime a η t ∈ slab a η B e ↔
      t.re ≤ e ∧ η^3*|t.im| ≤ ell a (slow a η B)*(slow a η t.re+a.T) ∧
      |t.im| ≤ a.q*(B-t.re) := by
  simp only [slab,wedge,mem_ofPred_eq,section_re,section_im _ he,slow_iff _ he]
  rw [show a.q*(slow a η B - slow a η t.re) = η^3*(a.q*(B-t.re)) by unfold slow; ring,
    mul_le_mul_iff_right₀ (pow_pos he 3)]

lemma time_le (he : 0 < η) (hz : z ∈ slab a η B e) : (time a η z).re ≤ e :=
  ((in_slab he).mp (by rwa [section_time _ he] : sectionTime a η (time a η z) ∈ slab a η B e)).1

lemma late_or_early (he : 0 < η) (hz : z ∈ slab a η B e) :
    z ∈ slab a η B (cut a η) ∨ time a η z ∈ region a η B e := by
  obtain ⟨h₁,_,h₂⟩ := (in_slab he).mp (by rwa [section_time _ he] :
    sectionTime a η (time a η z) ∈ slab a η B e)
  rcases le_total (time a η z).re (cut a η) with h|h
  · have hx := (slow_iff a he).mpr h
    rw [← section_re,section_time _ he] at hx
    exact Or.inl ⟨hx,hz.2⟩
  exact Or.inr ⟨h,h₁,h₂⟩

lemma region_slab (ha : a.Valid) (he : 0 < η) (hb : Apex a (slow a η B))
    (hg : 0 ≤ Iteration.gate a η) (ht : t ∈ region a η B e) :
    sectionTime a η t ∈ slab a η B e := by
  apply (in_slab he).mpr
  refine ⟨ht.2.1,?_,ht.2.2⟩
  have hu : 0 ≤ slow a η t.re := hg.trans ((slow_iff a he).mpr ht.1)
  have hl := (hb.left ha).le
  have hq := (q_pos ha).le
  have hh : ell a (slow a η B)*(a.T-1) = a.q*(slow a η B+1) :=
    div_mul_cancel₀ _ (sub_pos.mpr ha.one_lt_T).ne'
  have hv := mul_le_mul_of_nonneg_left ht.2.2 (pow_pos he 3).le
  unfold slow at *
  linarith only [hv,hh,hl,hq,mul_nonneg hl hu,mul_nonneg hq hu]

lemma at_cut (ht : sectionTime a η t ∈ slab a η B e)
    (hx : t.re = cut a η) : sectionTime a η t ∈ slab a η B (cut a η) :=
  ⟨by rw [section_re,hx],ht.2⟩

lemma back_region (ht : t ∈ region a η B e) (hα : |α| ≤ a.q)
    (hl : l ∈ Icc 0 (t.re-cut a η)) : back t α l ∈ region a η B e := by
  have hh := (abs_add_le t.im (l*α))
  rw [abs_mul,abs_of_nonneg hl.1] at hh
  simp only [region,mem_ofPred_eq,back_re,back_im]
  exact ⟨by linarith [hl.2],by linarith [hl.1,ht.2.1],by linarith only [hh,ht.2.2,mul_le_mul_of_nonneg_left hα hl.1]⟩

lemma section_back (a : Data) (η α l : ℝ) (t : ℂ) :
    sectionTime a η (back t α l) = back (sectionTime a η t) α (η^3*l) := by
  unfold sectionTime back
  push_cast
  ring

end Late
end DelayedHopf
