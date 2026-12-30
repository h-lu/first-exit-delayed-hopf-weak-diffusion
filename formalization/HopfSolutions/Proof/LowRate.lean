module

public import HopfSolutions.Proof.Paths

/-! Uniform low-mode suppression and comparison of the moving time and frequency coordinates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Contour


variable {a : Data} {b e ω α γ l : ℝ} {z : ℂ}

lemma neg_rate (ha : a.Valid) (h : Tilt a α γ) (hv : V ω z = α*U a ω z+γ)
    (hn : U a ω z-a.q*V ω z < 0) :
    rate α γ (U a ω z) ≤ U a ω z-a.q*V ω z := by
  have he : rate α γ (U a ω z) = U a ω z-α*V ω z := by rw [rate,hv]; ring
  rw [he]
  rcases h.hi.eq_or_lt with hx | hx
  · rw [hx]
  have hg : γ ≤ 0 := le_of_not_gt (fun ht => hx.ne (h.upper ht))
  have hu : U a ω z ≤ 0 := by
    by_contra! hu
    have hl : 0 < 1-a.q*α := by
      nlinarith [q_margin ha,mul_le_mul_of_nonneg_left h.hi (q_pos ha).le]
    rw [hv] at hn
    linarith only [mul_pos hl hu,mul_nonpos_of_nonneg_of_nonpos (q_pos ha).le hg,hn]
  have ht : V ω z ≤ 0 := hv.trans_le (add_nonpos (mul_nonpos_of_nonneg_of_nonpos h.lo hu) hg)
  exact sub_le_sub_left (mul_le_mul_of_nonpos_right h.hi ht) _

def lowRate (a : Data) := (a.q-a.p)/4
lemma lowRate_pos (ha : a.Valid) : 0 < lowRate a := by
  have := sub_pos.mpr ha.p_lt_q
  unfold lowRate; positivity

lemma low_rate (ha : a.Valid) (h : Tilt a α γ) (hv : V ω z = α*U a ω z+γ)
    (hz : z ∈ wedge a b e) (hb : b-a.p ≤ lowRate a) (hω : 1/2 ≤ ω) :
    rate α γ (U a ω z) ≤ -lowRate a := by
  have hs : 0 ≤ b-z.re := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hz.2.2) (q_pos ha)
  have hu : U a ω z-a.q*V ω z ≤ -lowRate a := by
    unfold lowRate at hb ⊢
    unfold U V
    linarith only [hb,mul_le_mul_of_nonneg_left ((le_abs_self z.im).trans hz.2.2) (q_pos ha).le,
      mul_nonneg (q_margin ha).le hs, mul_le_mul_of_nonneg_left hω (sub_nonneg.mpr ha.p_lt_q.le)]
  exact (neg_rate ha h hv (hu.trans_lt (neg_neg_of_pos (lowRate_pos ha)))).trans hu

lemma r_mono (ha : a.Valid) (hα : |α| ≤ a.q) (hl : 0 ≤ l) (z : ℂ) :
    r a (back z α l) ≤ r a z := by
  unfold r
  rw [back_re]
  have hi := (back_abs z (α := α) hl).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hα hl) _)
  linarith only [mul_le_mul_of_nonneg_left hi ha.p_pos.le,mul_nonneg (pq_margin ha).le hl]

lemma phi_mono (ha : a.Valid) (hα : |α| ≤ a.q) (hl : 0 ≤ l) (z : ℂ) :
    φ a (back z α l) ≤ φ a z := by
  have := ha.c_pos
  unfold φ
  gcongr
  exact r_mono ha hα hl z

lemma nu_step (ha : a.Valid) (hα : |α| ≤ a.q) (hl : 0 ≤ l) (z : ℂ) :
    |nu a (back z α l)-nu a z| ≤ 2*l := by
  have ht := abs_abs_sub_abs_le_abs_sub (back z α l).im z.im
  rw [back_im,add_sub_cancel_left,abs_mul,abs_of_nonneg hl] at ht
  have hu : |(|z.im+l*α| - |z.im|)| ≤ l :=
    ht.trans (mul_le_of_le_one_right hl (hα.trans ha.q_lt_one.le))
  unfold nu
  rw [back_im,back_re]
  exact abs_le.mpr ⟨by nlinarith [ha.p_lt_one,(abs_le.mp hu).1],
    by nlinarith [ha.p_pos,(abs_le.mp hu).2]⟩

lemma roof (ha : a.Valid) (hz : z ∈ wedge a b e) :
    r a z ≤ b-a.p-(1-a.p*a.q)*(b-z.re) := by
  unfold r
  linarith only [mul_le_mul_of_nonneg_left hz.2.2 ha.p_pos.le]

lemma nu_roof (ha : a.Valid) (hb : Apex a b) (hz : z ∈ wedge a b e) :
    |nu a z-nu a b| ≤ 2*(b-z.re) := by
  have hu := sub_nonneg.mpr (wedge_time ha hb hz).2
  simp only [nu,Complex.ofReal_re,Complex.ofReal_im,abs_zero,add_zero]
  rw [abs_le]
  constructor <;> nlinarith [abs_nonneg z.im,hz.2.2,ha.p_pos,ha.p_lt_one,ha.q_lt_one]

end Contour
end DelayedHopf
