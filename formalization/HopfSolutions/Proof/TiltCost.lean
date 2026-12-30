module

public import HopfSolutions.Proof.Tilt

/-! A lower bound on the forward derivative of the common exponent, including crossings of the real axis. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Contour


variable {a : Data} {α γ U r β : ℝ}

def rate (α γ U : ℝ) := (1-α^2)*U-α*γ

lemma rate_coercive (ha : a.Valid) (h : Tilt a α γ) (hb : β ∈ Icc (-α) α)
    (hr : (1-a.p*α)*U-a.p*γ ≤ r) :
    cost a * (a.p-β)^2 * |U| ≤
      (1-a.p*β)*max r 0 - a.c*rate α γ U := by
  have hd := h.speed ha hb.2
  have hl := h.bound ha hb
  have hp := ha.p_pos
  have hc := ha.c_pos
  unfold rate
  rcases le_total U 0 with hu | hu
  · rw [abs_of_nonpos hu]
    have hc' : cost a * (a.p-β)^2 ≤ a.c*(1-α^2) := by
      have hi : cost a ≤ a.c*(1-a.q^2)/4 := min_le_left ..
      linarith only [mul_le_mul_of_nonneg_left hl (cost_pos ha).le,hi,
        mul_le_mul_of_nonneg_left h.margin hc.le]
    linarith only [mul_nonneg hd.le (le_max_right r 0), mul_nonneg hc.le h.residue,
      mul_le_mul_of_nonpos_right hc' hu]
  rw [abs_of_nonneg hu]
  rcases le_or_gt γ 0 with hg | hg
  · have ht : (1-a.p*α)*U ≤ max r 0 := by
      linarith only [hr,le_max_left r 0,mul_nonpos_of_nonneg_of_nonpos hp.le hg]
    have he : (1-a.p*β)*(1-a.p*α) - a.c*(1-α^2) =
        (a.p-α)^2+a.p*(α-β)*(1-a.p*α) := by unfold Data.c; ring
    linarith only [mul_le_mul_of_nonneg_left ht hd.le, mul_nonneg hc.le h.residue,
      mul_le_mul_of_nonneg_right ((coercive ha h hb).trans_eq he.symm) hu]
  · have ht : (1-a.p*α)*((1-a.p*α)*U-a.p*γ) ≤ (1-a.p*β)*max r 0 :=
      (mul_le_mul_of_nonneg_left (hr.trans (le_max_left ..)) (h.speed ha le_rfl).le).trans
        (mul_le_mul_of_nonneg_right (sub_le_sub_left
          (mul_le_mul_of_nonneg_left hb.2 hp.le) _) (le_max_right ..))
    have hi : cost a ≤ (a.q-a.p)^2/4 := (min_le_right ..).trans (min_le_left ..)
    have hi' : cost a * (a.p-β)^2 ≤ (a.q-a.p)^2 := by
      linarith only [mul_le_mul_of_nonneg_left hl (cost_pos ha).le,hi]
    rw [h.upper hg] at ht ⊢
    have he : (1-a.p*a.q)*((1-a.p*a.q)*U-a.p*γ)-a.c*((1-a.q^2)*U-a.q*γ) =
        (a.q-a.p)^2*U+(a.q-a.p)*γ := by unfold Data.c; ring
    linarith only [ht,he,mul_le_mul_of_nonneg_right hi' hu,
      mul_nonneg (sub_nonneg.mpr ha.p_lt_q.le) hg.le]

lemma sq_max_secant {s t : ℝ} (h : s ≤ t) :
    (t-s) * max ((s+t)/2) 0 ≤ (max t 0 ^ 2 - max s 0 ^ 2)/2 := by
  rcases le_total t 0 with ht | ht
  · rw [max_eq_right ht,max_eq_right (h.trans ht),max_eq_right (by linarith : (s+t)/2 ≤ 0)]
    simp
  rw [max_eq_left ht]
  rcases le_total 0 s with hs | hs
  · rw [max_eq_left hs,max_eq_left (by linarith : 0 ≤ (s+t)/2)]
    linarith
  rw [max_eq_right hs]
  rcases le_total ((s+t)/2) 0 with hu | hu
  · rw [max_eq_right hu]; nlinarith [sq_nonneg t]
  · rw [max_eq_left hu]; nlinarith [sq_nonneg s]

lemma segment_mid (ha : a.Valid) (h : Tilt a α γ) (hb : β ∈ Icc (-α) α)
    {s t u l : ℝ} (hl : 0 ≤ l) (ht : t-s=(1-a.p*β)*l)
    (hs : (1-a.p*α)*u-a.p*γ ≤ s) (he : (1-a.p*α)*(u+l)-a.p*γ ≤ t) :
    cost a*(a.p-β)^2*|u+l/2| * l ≤
      (max t 0 ^ 2 - max s 0 ^ 2)/2 - a.c * (rate α γ (u+l/2)*l) := by
  have hi := rate_coercive ha h hb (U := u+l/2) (r := (s+t)/2) (by linarith)
  have hj := sq_max_secant (s := s) (t := t)
    (sub_nonneg.mp (ht.symm ▸ mul_nonneg (h.speed ha hb.2).le hl))
  rw [ht] at hj
  linarith only [hj,mul_le_mul_of_nonneg_right hi hl]

end Contour
end DelayedHopf
