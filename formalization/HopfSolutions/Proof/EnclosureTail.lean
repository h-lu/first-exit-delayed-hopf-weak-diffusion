module

public import HopfSolutions.Proof.EnclosureLow

/-! The high modes use the full divisors 15+l and 15−h, also at the endpoints. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Enclosure

open Arc EvenFlow


variable {w : ℂ} {a : Fields} {l h r : ℝ} {L : Budget ℝ}

lemma tail_compare {u v : Modes} (hu : Shape 0 u) {D : ℝ}
    (hd : ∀ n : ℤ, 4 ≤ |n| → Even n → D*‖u n‖ ≤ ‖v n‖) :
    D*‖tail u‖ ≤ ‖tail v‖ := by
  refine hasSum_le ?_ ((Arc.mass (tail u)).mul_left D) (Arc.mass (tail v))
  intro n
  rw [tail_apply,tail_apply]
  split_ifs with hn
  · by_cases he : Even n
    · exact hd n hn he
    rw [hu.parity n (by simpa [Int.even_iff] using he),norm_zero,mul_zero]
    exact norm_nonneg _
  simp

lemma high_square {n : ℤ} (hn : 4 ≤ |n|) : 15 ≤ (n:ℝ)^2-1 := by
  have h : (4:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast hn
  nlinarith [sq_abs (n:ℝ)]

lemma plus_tail (s : Model w a) (hr : r ∈ Span) (hl : l ≤ r) :
    (15+l)*UH a r ≤ ‖tail (EvenFlow.drive false w 1 0 a .plus r)‖ := by
  apply tail_compare (s.shapes _ hr).1
  intro n hn he
  have hn' : n ≠ 0 := by intro e; subst n; norm_num at hn
  rw [← s.plus_off hr he hn',norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [show (r:ℂ)-symbol n = ((r-1+(n:ℝ)^2 : ℝ):ℂ) by unfold symbol; push_cast; ring,
    Complex.norm_real,Real.norm_eq_abs]
  exact le_trans (by linarith only [high_square hn,hl]) (le_abs_self _)

lemma minus_tail (s : Model w a) (hr : r ∈ Span) (hh : r ≤ h) :
    (15-h)*VH a r ≤ ‖tail (EvenFlow.drive false w 1 0 a .minus r)‖ := by
  apply tail_compare (s.shapes _ hr).2.2
  intro n hn he
  have ht := congrArg norm (s.minus hr he)
  rw [norm_mul,norm_mul w,s.unitary,one_mul] at ht
  rw [← ht]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [norm_sub_rev]
  apply le_trans _ (norm_sub_norm_le _ _)
  rw [show symbol n = -(((n:ℝ)^2-1:ℝ):ℂ) by unfold symbol; push_cast; ring,
    norm_neg,Complex.norm_real,Real.norm_eq_abs,norm_mul,s.unitary,one_mul,
    Complex.norm_real,Real.norm_of_nonneg hr.1]
  linarith only [high_square hn,hh,le_abs_self ((n:ℝ)^2-1)]

lemma stock_tail (s : Model w a) (hr : r ∈ Span) {i : Side} {A B H : ℝ}
    (c : Stock (component a i) r A B H) :
    ‖tail (mul kernel0 (prim a i r))‖ ≤ (B+4*H)/3 := by
  apply (low_tail (prim_shape s i hr)).trans
  have := c.prim_second_le s hr
  have := c.prim_tail_le s hr
  gcongr

lemma tail_estimate {m u v : Modes} {D E R S : ℝ}
    (hm : D ≤ ‖tail m‖) (he : ‖off (m - (u + (1/2:ℂ) • v))‖ ≤ E)
    (hu : ‖tail u‖ ≤ R) (hv : ‖tail v‖ ≤ S) :
    D ≤ E + (R + S/2) := by
  have ha := (tail_le _).trans he
  rw [map_sub,map_add,map_smul] at ha
  have hb := norm_le_norm_sub_add (tail m) (tail u + (1/2:ℂ) • tail v)
  apply (hm.trans hb).trans
  apply add_le_add ha
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  exact add_le_add hu (by linarith)

lemma u_res (s : Model w a) (hr : r ∈ Span) (hl : l ≤ r) (hh : r ≤ h) (C : Covers a r L) :
    6*(15+l)*UH a r ≤ 6*ex h L + 2*L.b + 8*L.u + L.d + 4*L.v := by
  have he := tail_estimate (plus_tail s hr hl) (plus_error s hr hh C)
    (stock_tail s hr C.plus) (stock_tail s hr C.minus)
  linarith only [he]

lemma v_res (s : Model w a) (hr : r ∈ Span) (hh : r ≤ h) (C : Covers a r L) :
    6*(15-h)*VH a r ≤ 6*et h L + 2*L.d + 8*L.v + L.b + 4*L.u := by
  have he := tail_estimate (minus_tail s hr hh) (minus_error s hr hh C).rest
    (stock_tail s hr C.minus) (stock_tail s hr C.plus)
  linarith only [he]

end Enclosure
end DelayedHopf
