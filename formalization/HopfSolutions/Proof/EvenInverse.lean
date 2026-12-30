module

public import HopfSolutions.Proof.HistoryBound

/-! Bounded multipliers for the nonsingular even components. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace EvenFlow

open Arc


variable {w : ℂ} {x : ℝ} {a : Modes} {n : ℤ}

def evenWeight (n : ℤ) : ℂ := if 2 ≤ |n| then ((n:ℂ)^2-1)⁻¹ else 0

lemma even_symbol (hn : 2 ≤ |n|) : 3 ≤ ‖(n:ℂ)^2-1‖ := by
  have ha : 2 ≤ |(n:ℝ)| := by exact_mod_cast hn
  have hh : 3 ≤ (n:ℝ)^2-1 := by nlinarith [sq_abs (n:ℝ)]
  rw [show (n:ℂ)^2-1 = (((n:ℝ)^2-1:ℝ):ℂ) by push_cast; rfl,
    Complex.norm_real,Real.norm_eq_abs]
  exact hh.trans (le_abs_self _)

lemma evenWeight_bound (n : ℤ) : ‖evenWeight n‖ ≤ 1/3 := by
  unfold evenWeight
  split_ifs with h
  · rw [norm_inv,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (even_symbol h)
  norm_num

def R := diag evenWeight (1/3) evenWeight_bound

lemma R_apply (a : Modes) (n : ℤ) : R a n = evenWeight n*a n := rfl
lemma R_bound (a : Modes) : ‖R a‖ ≤ 1/3*‖a‖ := diag_norm evenWeight_bound a
lemma R_zero (a : Modes) : R a 0 = 0 := by simp [R_apply,evenWeight]
lemma R_shape (ha : Shape 0 a) : Shape 0 (R a) := by
  constructor
  · intro n; simp [R_apply,evenWeight,ha.sym n]
  intro n hn; rw [R_apply,ha.parity _ hn,mul_zero]

lemma atom_shape : Shape 0 (atom 0) := by
  constructor
  · intro n; simp [atom_apply]
  intro n hn
  rw [atom_apply,ite_eq_right (by omega)]
lemma center_shape (a : Modes) : Shape 0 (center a) := by
  rw [center_eq]; exact atom_shape.scale _

def centerFac (w : ℂ) (x : ℝ) := w/(w*x-1)

lemma zone_norm (hw : w ∈ zone) : ‖w‖ ≤ 1.0001 := hw.1.le
lemma zone_re (hw : w ∈ zone) : w.re ≤ 0.5 := by
  have ht := Complex.re_le_norm (1+w)
  rw [Complex.add_re,Complex.one_re] at ht
  linarith only [ht,hw.2]

lemma center_gap (hw : w ∈ zone) (hx : x ∈ Span) :
    0.5 ≤ ‖w*x - 1‖ := by
  rw [norm_sub_rev]
  apply le_trans _ (Complex.re_le_norm _)
  rw [Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero]
  linarith only [mul_le_mul_of_nonneg_right (zone_re hw) hx.1,hx.2]

lemma center_ne (hw : w ∈ zone) (hx : x ∈ Span) : w*x - 1 ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (center_gap hw hx))

lemma centerFac_bound (hw : w ∈ zone) (hx : x ∈ Span) : ‖centerFac w x‖ ≤ 3 := by
  rw [centerFac,norm_div,div_le_iff₀ (norm_pos_iff.mpr (center_ne hw hx))]
  linarith only [zone_norm hw,center_gap hw hx]

lemma centerFac_cont (hw : w ∈ zone) : ContinuousOn (centerFac w) Span := by
  unfold centerFac
  exact continuousOn_const.div (by fun_prop) (fun _ hx => center_ne hw hx)

lemma centerFac_param (hx : x ∈ Span) : DifferentiableOn ℂ (fun w => centerFac w x) zone := by
  unfold centerFac
  exact differentiableOn_id.div (by fun_prop) (fun _ hw => center_ne hw hx)

lemma even_off (hn : Even n) (h : n ≠ 0) : 2 ≤ |n| := by
  have := Int.even_iff.mp hn
  rcases le_total 0 n with hi|hi
  · rw [abs_of_nonneg hi]; omega
  rw [abs_of_nonpos hi]; omega

end EvenFlow
end DelayedHopf
