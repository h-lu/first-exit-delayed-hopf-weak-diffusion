module

public import HopfSolutions.Proof.EnclosureCell

/-! Error propagation for the linear forms and the three complex divisors. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Enclosure

open Arc EvenFlow


variable {w z : ℂ} {a : Fields} {r : ℝ} {C : Cell} {P : Disc} {q : Quad ℂ} {d : Quad Disc}

lemma In.norm (h : In z P) : ‖z‖ ≤ ‖P.c‖+P.r := by
  rw [add_comm]
  exact (norm_le_norm_sub_add z P.c).trans (add_le_add h le_rfl)

lemma In.bound (h : In z P) {m : ℝ} (hm : ‖P.c‖ ≤ m) : ‖z‖ ≤ m+P.r :=
  h.norm.trans (add_le_add hm le_rfl)

lemma In.nn (h : In z P) : 0 ≤ P.r := (norm_nonneg _).trans h

lemma InQuad.rx_le (t : InQuad q d) :
    ‖rx q - rx (centers d)‖ ≤ rx (radii d) := by
  rw [show rx q - rx (centers d) = 4*(q.f-d.f.c)+4*(q.x-d.x.c)+2*(q.z-d.z.c)+2*(q.t-d.t.c) by
    simp [rx,centers]; ring]
  unfold rx radii
  apply (norm_add_le ..).trans
  apply add_le_add ((norm_add_le ..).trans _) _
  · apply add_le_add ((norm_add_le ..).trans _) _
    · rw [norm_mul,norm_mul,Complex.norm_ofNat]
      exact add_le_add (mul_le_mul_of_nonneg_left t.f (by norm_num))
        (mul_le_mul_of_nonneg_left t.x (by norm_num))
    rw [norm_mul,Complex.norm_ofNat]; exact mul_le_mul_of_nonneg_left t.z (by norm_num)
  rw [norm_mul,Complex.norm_ofNat]; exact mul_le_mul_of_nonneg_left t.t (by norm_num)

lemma InQuad.rz_le (t : InQuad q d) :
    ‖rz q - rz (centers d)‖ ≤ rz (radii d) := by
  rw [show rz q - rz (centers d) = 2*(q.f-d.f.c)+(q.x-d.x.c)+4*(q.z-d.z.c)+2*(q.t-d.t.c) by
    simp [rz,centers]; ring]
  unfold rz radii
  apply (norm_add_le ..).trans
  apply add_le_add ((norm_add_le ..).trans _) _
  · apply add_le_add ((norm_add_le ..).trans _) _
    · rw [norm_mul,Complex.norm_ofNat]
      exact add_le_add (mul_le_mul_of_nonneg_left t.f (by norm_num)) t.x
    rw [norm_mul,Complex.norm_ofNat]; exact mul_le_mul_of_nonneg_left t.z (by norm_num)
  rw [norm_mul,Complex.norm_ofNat]; exact mul_le_mul_of_nonneg_left t.t (by norm_num)

lemma InQuad.rt_le (t : InQuad q d) :
    ‖rt q - rt (centers d)‖ ≤ rt (radii d) := by
  rw [show rt q - rt (centers d) = 2*(q.f-d.f.c)+2*(q.x-d.x.c)+4*(q.z-d.z.c)+4*(q.t-d.t.c) by
    simp [rt,centers]; ring]
  unfold rt radii
  apply (norm_add_le ..).trans
  apply add_le_add ((norm_add_le ..).trans _) _
  · apply add_le_add ((norm_add_le ..).trans _) _
    · rw [norm_mul,norm_mul,Complex.norm_ofNat]
      exact add_le_add (mul_le_mul_of_nonneg_left t.f (by norm_num))
        (mul_le_mul_of_nonneg_left t.x (by norm_num))
    rw [norm_mul,Complex.norm_ofNat]; exact mul_le_mul_of_nonneg_left t.z (by norm_num)
  rw [norm_mul,Complex.norm_ofNat]; exact mul_le_mul_of_nonneg_left t.t (by norm_num)

lemma rg_le {x z t : ℂ} {u v w : Disc} (hx : In x u) (hz : In z v) (ht : In t w) :
    ‖rg x z t - rg u.c v.c w.c‖ ≤ rg u.r v.r w.r := by
  rw [show rg x z t - rg u.c v.c w.c = 2*(x-u.c)+2*(z-v.c)+(t-w.c) by unfold rg; ring]
  apply (norm_add_le ..).trans
  apply add_le_add ((norm_add_le ..).trans _) ht
  rw [norm_mul,norm_mul,Complex.norm_ofNat]
  exact add_le_add (mul_le_mul_of_nonneg_left hx (by norm_num))
    (mul_le_mul_of_nonneg_left hz (by norm_num))

lemma gap_mid (hr : r ∈ Icc C.l C.h) : ‖(r:ℂ)-(C.mid:ℂ)‖ ≤ C.gap := by
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
  unfold Cell.gap Cell.width Cell.mid
  constructor <;> linarith only [hr.1,hr.2]

lemma div_x (hr : r ∈ Icc C.l C.h) : 3+C.l ≤ ‖3+(r:ℂ)‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  norm_num
  exact hr.1

lemma div_z (s : Model w a) (hr : r ∈ Span) : 1 ≤ ‖(r:ℂ)-w⁻¹‖ := by
  rw [← one_mul ‖(r:ℂ)-w⁻¹‖,← s.unitary,← norm_mul,mul_sub,mul_inv_cancel₀ s.ne,norm_sub_rev]
  apply le_trans _ (Complex.re_le_norm _)
  rw [Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  linarith only [s.unitary,mul_nonpos_of_nonpos_of_nonneg s.left hr.1]

lemma div_t (s : Model w a) (hr : r ∈ Span) {h : ℝ} (hh : r ≤ h) :
    3-h ≤ ‖(r:ℂ)+3*w⁻¹‖ := by
  rw [add_comm,← sub_neg_eq_add]
  apply le_trans _ (norm_sub_norm_le _ _)
  rw [norm_mul,norm_inv,s.unitary,inv_one,mul_one,Complex.norm_ofNat,norm_neg,Complex.norm_real,
    Real.norm_of_nonneg hr.1]
  linarith

end Enclosure
end DelayedHopf
