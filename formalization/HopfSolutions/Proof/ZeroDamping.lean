module

public import HopfSolutions.Proof.ZeroEquation

/-! Opposite zero mode on the steeper backward line and the distance loss along it. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace ZeroMode

open Passage Tracks Spectral Carrier Scaled Modal Segment
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ}
variable {J : Jet} {P Q : Field.Packet} {f g : Field.Series}
variable {G : Trace} {U V : ℂ → Jet} {S : Set ℂ}

def steep (a : Data) := 1 + 2*Complex.I*a.p

lemma steep_parts (a : Data) : (steep a).re = 1 ∧ (steep a).im = 2*a.p := by
  simp [steep]

lemma steep_norm (ha : a.Valid) : ‖steep a‖ ≤ 3 := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [(steep_parts a).1,(steep_parts a).2,abs_one,abs_of_pos (by have := ha.p_pos; positivity)]
  linarith [ha.p_lt_one]

lemma steep_rate (a : Data) (η : ℝ) :
    (fast a η .reflected (steep a)).re = -(a.p/η) := by
  simp [fast,Channel.coeff,Data.Λ,steep]
  ring

lemma fast_re (a : Data) (η : ℝ) (i : Channel) :
    (fast a η i (velocity a i 0)).re = 0 := by
  cases i <;> simp [fast,Channel.coeff,velocity,Data.Λ]

lemma steep_path (hs : Shape a b η B F) (hρ : Atlas.Size a b.h₀ ρ)
    (hz : z ∈ triangle a F.left F.right) (hu : upper a F ρ z) (hx : x ∈ Icc F.left z.re) :
    along z (steep a) x ∈ triangle a F.left F.right := by
  obtain ⟨t,ht,_,hy⟩ := hu
  have hp := hs.valid.p_pos
  have he : (along z (steep a) x).re = x := by simp [along,(steep_parts a).1]
  refine ⟨by rw [he]; exact hx.1,he.trans_le (hx.2.trans hz.2.1),?_⟩
  rw [he,along_im,(steep_parts a).2]
  have hh := hs.clearance hz
  rw [Passage.projected,upper_re,upper_im] at hh
  have hw : ρ ≤ a.Y/32 := by
    linarith [hs.lower,(lt_min_iff.mp hs.upper).2,(lt_min_iff.mp hρ.small).1]
  have ha := mul_le_of_le_one_left
    (hs.margins.left.trans_le hs.lower).le hs.valid.p_lt_one.le
  have hv : 0 ≤ z.im + (x-z.re)*(2*a.p) := by
    linarith [mul_le_mul_of_nonneg_left hx.1 hp.le,hs.budget.1,
      (lt_min_iff.mp hs.upper).2,hs.valid.Y_pos]
  rw [abs_of_nonneg hv]
  linarith [hz.2.2,le_abs_self z.im,mul_le_mul_of_nonneg_left hx.2 hp.le]

lemma dist_lipschitz (a : Data) (F : Frame) (z t : ℂ) :
    F.dist a z ≤ F.dist a t + ‖t-z‖ := by
  have hc (c : ℂ) : ‖c-z‖ ≤ ‖c-t‖+‖t-z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  unfold Frame.dist
  cases F.center with
  | none => exact le_add_of_nonneg_right (norm_nonneg _)
  | some T =>
    dsimp only
    rw [← min_add_add_right,← min_add_add_right]
    exact min_le_min (le_add_of_nonneg_right (norm_nonneg _)) (min_le_min (hc _) (hc _))

lemma back_ratio (h : Range η (F.dist a (along z c x))) (hc : ‖c‖ ≤ 3) (hx : x ≤ z.re) :
    F.dist a z ≤ (1+3*(z.re-x)/η)*F.dist a (along z c x) := by
  have hd : ‖along z c x-z‖ ≤ 3*(z.re-x) := by
    rw [along,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hx),neg_sub,mul_comm]
    exact mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hx)
  apply (dist_lipschitz ..).trans
  rw [add_mul,one_mul]
  apply add_le_add le_rfl
  apply hd.trans
  rw [div_mul_eq_mul_div,le_div_iff₀ h.ep]
  exact mul_le_mul_of_nonneg_left h.small (mul_nonneg (by norm_num) (sub_nonneg.mpr hx))

end ZeroMode
end DelayedHopf
