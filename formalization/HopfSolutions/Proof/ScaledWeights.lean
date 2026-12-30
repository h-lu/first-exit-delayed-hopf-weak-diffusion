module

public import HopfSolutions.Proof.ScaledDamping
public import HopfSolutions.Proof.AtlasAssemble

/-! Comparison weights for the provisional and improved carrier estimates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Scaled

open Passage Tracks Growth Spectral Carrier

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ R₀ x y w Y : ℝ}
variable {t z : ℂ} {i : Channel} {j : Side} {p : Patch} {F₀ : Frame}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad}
variable {m d : ℕ} {n l : ℤ} {q : Bool} {J U V : Jet} {f g : Field.Series} {P Q : Field.Packet}


def amp (r : ℝ) := (Real.sqrt r)⁻¹
def fraction (η r : ℝ) := Real.sqrt (Real.sqrt (η/r))

structure Range (η r : ℝ) : Prop where
  ep : 0 < η
  small : η ≤ r
  cap : r ≤ 1

lemma amp_pos (hr : 0 < r) : 0 < amp r := by unfold amp; positivity
lemma amp_sq (hr : 0 < r) : amp r ^ 2 = r⁻¹ := by rw [amp,inv_pow,Real.sq_sqrt hr.le]
lemma amp_inv (hr : 0 < r) : (amp r ^ 2)⁻¹ = r := by rw [amp_sq hr,inv_inv]
lemma amp_sqrt (hr : 0 < r) : amp r*Real.sqrt r = 1 := inv_mul_cancel₀ (Real.sqrt_pos.mpr hr).ne'

lemma amp_three (hr : 0 < r) : amp r ^ 3 = (Real.rpow r (3/2))⁻¹ := by
  rw [amp,inv_pow,Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hr.le]
  norm_num

namespace Range
variable (h : Range η r)
include h

lemma rp : 0 < r := h.ep.trans_le h.small
lemma eta : η ≤ 1 := h.small.trans h.cap
lemma ap : 0 < amp r := amp_pos h.rp
lemma fp : 0 < fraction η r := by
  have := h.ep
  have := h.rp
  unfold fraction
  positivity

lemma a1 : 1 ≤ amp r := by
  rw [amp,one_le_inv₀ (Real.sqrt_pos.mpr h.rp)]
  simpa using Real.sqrt_le_sqrt h.cap

lemma f1 : fraction η r ≤ 1 := by
  simpa [fraction] using Real.sqrt_le_sqrt (Real.sqrt_le_sqrt ((div_le_one h.rp).mpr h.small))

omit h in
lemma f2 (η r : ℝ) : fraction η r^2 = Real.sqrt (η/r) := Real.sq_sqrt (Real.sqrt_nonneg _)

lemma f4 : fraction η r^4 = η/r := by
  rw [show (4:ℕ) = 2*2 by rfl,pow_mul,f2, Real.sq_sqrt (div_nonneg h.ep.le h.rp.le)]

lemma ratio : η*amp r^2 = fraction η r^4 := by rw [amp_sq h.rp,h.f4,div_eq_mul_inv]
lemma e_le : η ≤ fraction η r^4 := by
  rw [h.f4]
  exact le_div_self h.ep.le h.rp h.cap
lemma a_pow {d m : ℕ} (hd : d ≤ m) : amp r ^ d ≤ amp r ^ m :=
  pow_le_pow_right₀ h.a1 hd
lemma f_pow {d m : ℕ} (hd : d ≤ m) : fraction η r ^ m ≤ fraction η r ^ d :=
  pow_le_pow_of_le_one h.fp.le h.f1 hd
lemma w2 : fraction η r ^ 2 ≤ Field.weight η r := by
  rw [f2]
  exact le_add_of_nonneg_left (Hyperbolic.cube_nonneg h.rp.le)
lemma w0 : 0 < Field.weight η r := Field.weight_pos h.rp _
lemma w1 : Field.weight η r ≤ 2 := Field.weight_le h.ep h.small h.cap

lemma extra : amp r^3 ≤ amp r^5 * Field.weight η r := by
  have ht := Field.weight_radius h.rp h.cap η
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (pow_pos h.ap 5).le)
  rw [show amp r^5 = amp r^3*amp r^2 by ring,amp_sq h.rp,mul_assoc,inv_mul_cancel₀ h.rp.ne',mul_one]

end Range


def ratioBound (a : Data) := 4 / a.p

lemma ratio_one (ha : a.Valid) : 1 ≤ ratioBound a :=
  (le_div_iff₀ ha.p_pos).mpr (by linarith [ha.p_lt_one])

lemma sideways (ha : a.Valid) (ht : 0 ≤ (a.Λ*t).re)
    (hr : z.re ≤ t.re) (hi : z.im = t.im) (hz : 0 ≤ (a.Λ*z).re) :
    ‖z‖ ≤ ratioBound a * ‖t‖ := by
  have hp := ha.p_pos
  rw [ratioBound,div_mul_eq_mul_div,le_div_iff₀ hp]
  have ht' := projected_bound ha t
  rw [projected] at ht ht' hz
  have hi' := Complex.abs_im_le_norm t
  have hu : |z.re| * a.p ≤ (a.p*t.re+t.im)+|t.im| := by
    rcases le_total 0 z.re with h|h
    · rw [abs_of_nonneg h]
      linarith [mul_le_mul_of_nonneg_left hr hp.le,neg_le_abs t.im]
    rw [abs_of_nonpos h]
    linarith [le_abs_self t.im,show 0 ≤ a.p*z.re+t.im by rwa [hi] at hz]
  apply (mul_le_mul_of_nonneg_right (Complex.norm_le_abs_re_add_abs_im _) hp.le).trans
  rw [add_mul,hi]
  linarith [mul_le_of_le_one_right (abs_nonneg t.im) ha.p_lt_one.le]

lemma horizontal_dist (hs : Shape a b η B F₀)
    (hz : z ∈ triangle a F₀.left F₀.right) (ht : t ∈ triangle a F₀.left F₀.right)
    (hr : t.re ≤ z.re) (hi : z.im = t.im) :
    F₀.dist a z ≤ ratioBound a * F₀.dist a t := by
  have h₁ := ratio_one hs.valid
  cases hc : F₀.center with
  | none => simpa [Frame.dist,hc]
  | some x =>
    have hh := hs.center x hc
    rw [Atlas.dist_form hc,Atlas.dist_form hc,hh]
    have h₀ := zero_le_one.trans h₁
    rw [mul_min_of_nonneg _ _ h₀,mul_min_of_nonneg _ _ h₀]
    refine le_min ((min_le_left ..).trans (by simpa)) ?_
    apply (min_le_right ..).trans
    refine min_le_min ?_ ?_
    · exact sideways hs.valid (hs.budget.1.le.trans (hs.clearance ht))
        (by rw [upper_re,upper_re]; linarith) (by rw [upper_im,upper_im,hi])
        (hs.budget.1.le.trans (hs.clearance hz))
    exact sideways hs.valid (hs.budget.1.le.trans (hs.clearance (mirror ht)))
      (by rw [upper_re,upper_re,Complex.conj_re,Complex.conj_re]; linarith)
      (by rw [upper_im,upper_im,Complex.conj_im,Complex.conj_im,hi])
      (hs.budget.1.le.trans (hs.clearance (mirror hz)))

structure Earlier (a : Data) (η r R : ℝ) : Prop where
  valid : a.Valid
  now : Range η r
  prev : Range η R
  dist : r ≤ ratioBound a * R

namespace Earlier
variable (h : Earlier a η r R)
include h

lemma ratio : 1 ≤ ratioBound a := ratio_one h.valid

lemma height : amp R ≤ ratioBound a * amp r := by
  have hp := h.now.rp
  have hR := h.prev.rp
  have ha := h.now.ap
  have hb := h.prev.ap
  have hk := h.ratio
  have hh : 0 < ratioBound a := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,amp_sq hp,amp_sq hR,← one_div,← div_eq_mul_inv,div_le_div_iff₀ hR hp,one_mul]
  exact h.dist.trans (mul_le_mul_of_nonneg_right (by nlinarith) hR.le)

lemma frac : fraction η R ≤ ratioBound a * fraction η r := by
  have h₁ := h.ratio
  have he := h.now.ep
  have hp := h.now.rp
  have hR := h.prev.rp
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0)
    (mul_nonneg (zero_le_one.trans h₁) h.now.fp.le)
  rw [mul_pow,h.now.f4,h.prev.f4,← mul_div_assoc,div_le_div_iff₀ hR hp,mul_comm (_^4)]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ he.le
  exact h.dist.trans (mul_le_mul_of_nonneg_right (by
    simpa only [pow_one] using pow_le_pow_right₀ h₁ (by decide : 1 ≤ 4)) hR.le)

end Earlier

variable {U₀ V₀ : ℂ → Jet} {F : Frame} {G : Trace} {I : Set ℝ} {s u : ℝ} {c : ℂ}

lemma Route.earlier (h : Route a b η χ χ₀ B X F G U₀ V₀ u z 1 I)
    (hs : Shape a b η H F) (hk : 2 ≤ b.Kstar) (hx : x ∈ I) (hy : y ∈ I)
    (hxy : x ≤ y) : Earlier a η (F.dist a (along z 1 y)) (F.dist a (along z 1 x)) :=
  ⟨hs.valid,⟨hs.pos,hs.dist_eta hk (h.triangle_at hy),dist_cap ..⟩,
    ⟨hs.pos,hs.dist_eta hk (h.triangle_at hx),dist_cap ..⟩,
    horizontal_dist hs (h.triangle_at hy) (h.triangle_at hx)
      (by rwa [(one_slope hs.valid).re,(one_slope hs.valid).re]) (by simp [along])⟩
end Scaled
end DelayedHopf
