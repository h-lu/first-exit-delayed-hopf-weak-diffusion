module

public import HopfSolutions.Proof.SegmentContinue

/-! Closed upper and lower strips and the regular part, with explicit overlap. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Segment

open Passage Tracks Spectral Carrier Scaled Modal
open DelayedHopf.Growth hiding amp

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ}

def left (F : Frame) (ρ : ℝ) (z : ℂ) :=
  ∀ x, F.center = some x → z.re ≤ x-ρ

def middle (a : Data) (F : Frame) (ρ : ℝ) (z : ℂ) :=
  left F ρ z ∨ |z.im| ≤ a.Y-ρ

def upper (a : Data) (F : Frame) (ρ : ℝ) (z : ℂ) :=
  ∃ x, F.center = some x ∧ x-ρ ≤ z.re ∧ a.Y-ρ ≤ z.im

lemma sides (a : Data) (F : Frame) (ρ : ℝ) (z : ℂ) :
    middle a F ρ z ∨ upper a F ρ z ∨ upper a F ρ (conj z) := by
  by_cases hl : left F ρ z
  · exact Or.inl (Or.inl hl)
  by_cases hm : |z.im| ≤ a.Y-ρ
  · exact Or.inl (Or.inr hm)
  unfold left at hl
  push Not at hl
  obtain ⟨x,hx,hs⟩ := hl
  have he := mt abs_le.mpr hm
  by_cases hp : a.Y-ρ ≤ z.im
  · exact Or.inr (Or.inl ⟨x,hx,hs.le,hp⟩)
  exact Or.inr (Or.inr ⟨x,hx,by rw [Complex.conj_re]; exact hs.le,
    by rw [Complex.conj_im]; linarith [lt_of_not_ge (fun h => he ⟨h,(lt_of_not_ge hp).le⟩)]⟩)

lemma start_left (hs : Shape a b η B F) (hρ : Atlas.Size a b.h₀ ρ)
    (hz : z.re = F.left) : left F ρ z := by
  intro x hx
  rw [hz,hs.center _ hx]
  linarith [hs.lower,(lt_min_iff.mp hρ.small).1,hρ.pos]

lemma middle_back (hm : middle a F ρ z) (hs : s ≤ z.re) : middle a F ρ (along z 1 s) := by
  rcases hm with hl|hy
  · left
    intro x hx
    have hh : (along z 1 s).re = s := by simp [along]
    rw [hh]
    exact hs.trans (hl x hx)
  right
  simpa [along]

lemma far (hρ : Atlas.Size a b.h₀ ρ) (hm : middle a F ρ z) :
    ρ ≤ F.dist a z := by
  have h₁ := (lt_min_iff.mp (lt_min_iff.mp hρ.small).2).1.le
  cases hx : F.center with
  | none => simpa [Frame.dist,hx]
  | some x =>
    rw [Atlas.dist_form hx]
    refine le_min h₁ (le_min ?_ ?_)
    · rcases hm with hl|hy
      · apply le_trans _ (Complex.re_le_norm _)
        rw [upper_re]
        linarith [hl x hx]
      apply le_trans _ (Complex.im_le_norm _)
      rw [upper_im]
      linarith [le_abs_self z.im]
    rcases hm with hl|hy
    · apply le_trans _ (Complex.re_le_norm _)
      rw [upper_re,Complex.conj_re]
      linarith [hl x hx]
    apply le_trans _ (Complex.im_le_norm _)
    rw [upper_im,Complex.conj_im]
    linarith [neg_le_abs z.im]

lemma in_upper (hs : Shape a b η B F) (hρ : Atlas.Size a b.h₀ ρ)
    (hz : z ∈ triangle a F.left F.right) (hu : upper a F ρ z) :
    Atlas.Region a F ρ z .upper := by
  obtain ⟨x,hx,hw,hy⟩ := hu
  refine ⟨x,hx,?_⟩
  have he := hs.clearance hz
  rw [← hs.center x hx,Passage.projected,upper_re,upper_im] at he
  have hp := hs.valid.p_pos
  have hr := mul_le_of_le_one_right hρ.pos.le hs.valid.p_lt_one.le
  have hc := hs.budget.1
  have hv := mul_le_mul_of_nonneg_left hw hp.le
  have h₁ : |x-z.re| ≤ ρ/a.p := by
    rw [abs_le]
    constructor
    · rw [neg_le,le_div_iff₀ hp]; linarith
    rw [le_div_iff₀ hp]; linarith
  have h₂ : |a.Y-z.im| ≤ ρ := by rw [abs_le]; constructor <;> linarith
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [upper_re,upper_im,Atlas.reach]
  apply (add_le_add h₁ h₂).trans
  field_simp
  linarith [hρ.pos]


lemma overlap (ha : a.Valid) (hρ : Atlas.Size a b.h₀ ρ) {q : Patch}
    (hp : Atlas.Region a F ρ z p) (hq : Atlas.Region a F ρ z q) (hne : p ≠ q) :
    ρ ≤ F.dist a z := by
  have hh (hu : Atlas.Region a F ρ z .upper) (hl : Atlas.Region a F ρ z .lower) : False := by
    obtain ⟨x,_,hx⟩ := hu
    obtain ⟨y,_,hy⟩ := hl
    have hv := Atlas.tip_im hρ hy
    rw [Complex.conj_im] at hv
    linarith [ha.Y_pos,Atlas.tip_im hρ hx]
  cases p <;> cases q <;> first | exact hp | exact hq | exact (hne rfl).elim | exact (hh hp hq).elim | exact (hh hq hp).elim

lemma partition (hs : Shape a b η B F) (hρ : Atlas.Size a b.h₀ ρ)
    (hz : z ∈ triangle a F.left F.right) (h : ¬middle a F ρ z) :
    ∃ x p, x ∈ Icc F.left z.re ∧ middle a F ρ (along z 1 x) ∧
      ∀ s ∈ Icc x z.re, Atlas.Region a F ρ (along z 1 s) p := by
  have ht (x) (hx : F.center = some x) : F.left ≤ x-ρ := by
    rw [hs.center _ hx]
    linarith [hs.lower,(lt_min_iff.mp hρ.small).1,hρ.pos]
  have hm (x) (hx : F.center = some x) : middle a F ρ (along z 1 (x-ρ)) := by
    left
    intro y hy
    rw [(one_slope hs.valid).re,Option.some.inj (hx.symm.trans hy)]
  rcases (sides a F ρ z).resolve_left h with ⟨x,hx,hw,hu⟩|⟨x,hx,hw,hu⟩
  · refine ⟨x-ρ,.upper,⟨ht x hx,hw⟩,hm x hx,fun s hr => ?_⟩
    exact in_upper hs hρ ((one_slope hs.valid).back hz ⟨(ht _ hx).trans hr.1,hr.2⟩)
      ⟨x,hx,by rw [(one_slope hs.valid).re]; exact hr.1,by simpa [along] using hu⟩
  rw [Complex.conj_re] at hw
  refine ⟨x-ρ,.lower,⟨ht x hx,hw⟩,hm x hx,fun s hr => ?_⟩
  exact in_upper hs hρ (mirror ((one_slope hs.valid).back hz ⟨(ht _ hx).trans hr.1,hr.2⟩))
    ⟨x,hx,by rw [Complex.conj_re,(one_slope hs.valid).re]; exact hr.1,by simpa [along] using hu⟩
end Segment
end DelayedHopf
