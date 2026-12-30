module

public import HopfSolutions.Proof.ArcOrigin

/-! Odd symbols and the nondivided form of the hatted system. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


variable {w b : ℂ} {n : ℤ} {x : ℝ}

lemma odd_cases (hn : Odd n) : |n| = 1 ∨ 3 ≤ |n| := by
  obtain ⟨k,hk⟩ := hn
  rcases le_total 0 n with h|h
  · rw [abs_of_nonneg h]; omega
  rw [abs_of_nonpos h]; omega

lemma unit_channel (hw : ‖w‖ = 1) (i : Side) : ‖channel w i‖ = 1 := by
  cases i
  · exact norm_one
  exact hw

lemma unit_mul (hb : ‖b‖ = 1) (hx : 0 ≤ x) : ‖b*x‖ = x := by
  rw [norm_mul,hb,one_mul,Complex.norm_real,Real.norm_of_nonneg hx]

lemma symbol_one (hn : |n| = 1) : symbol n = 0 := by
  rcases le_total 0 n with h|h
  · rw [abs_of_nonneg h] at hn; norm_num [symbol,hn]
  rw [abs_of_nonpos h] at hn
  norm_num [symbol,show n = -1 by omega]

lemma symbol_size (hn : 3 ≤ |n|) : 8 ≤ ‖symbol n‖ := by
  have ha : 3 ≤ |(n:ℝ)| := by exact_mod_cast hn
  rw [show symbol n = ((1-(n:ℝ)^2:ℝ):ℂ) by simp [symbol],Complex.norm_real,Real.norm_eq_abs]
  exact (show 8 ≤ -(1-(n:ℝ)^2) by nlinarith [sq_abs (n:ℝ)]).trans (neg_le_abs _)

lemma symbol_gap (hb : ‖b‖ = 1) (hx : x ∈ Icc (0:ℝ) 1) (hn : 3 ≤ |n|) :
    7 ≤ ‖b*x - symbol n‖ := by
  rw [norm_sub_rev]
  apply le_trans _ (norm_sub_norm_le _ _)
  rw [unit_mul hb hx.1]
  linarith only [hx.2,symbol_size hn]

lemma odd_denom (hb : ‖b‖ = 1) (hx : x ∈ Ioc (0:ℝ) 1) (hn : Odd n) :
    b*x - symbol n ≠ 0 := by
  rw [← norm_pos_iff]
  rcases odd_cases hn with h|h
  · rw [symbol_one h,sub_zero,unit_mul hb hx.1.le]; exact hx.1
  exact lt_of_lt_of_le (by norm_num) (symbol_gap hb ⟨hx.1.le,hx.2⟩ h)

lemma hat_symbol (hw : w ∈ zone) (i : Side) (hx : x ∈ Icc (0:ℝ) 1) (hn : Odd n) :
    (channel w i*x - symbol n)*hat w i x n = channel w i*x*mean w (hat w) i x n := by
  rcases odd_cases hn with h|h
  · have hp := congrArg (fun a : Modes => a n) (hat_fundamental hw i (disk_unit hx))
    simp only [P_apply,ite_eq_left h] at hp
    rw [symbol_one h,sub_zero,hp]
  have hs : (n:ℂ)^2-1 ≠ 0 := by
    rw [← neg_sub,neg_ne_zero]
    exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (symbol_size h))
  have hp := congrArg (fun a : Modes => a n) (hat_high hw i (disk_unit hx))
  simp only [high_apply,ite_eq_left h,smul_apply,Q_apply,sub_apply,invWeight] at hp
  have hm := congrArg (fun z => ((n:ℂ)^2-1)*z) hp
  field_simp at hm
  unfold symbol
  linear_combination hm

end Arc
end DelayedHopf
