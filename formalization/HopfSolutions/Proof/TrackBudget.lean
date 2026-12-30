module

public import HopfSolutions.Proof.TrackIntegral

/-! An exponential integral budget that absorbs one angular derivative. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Tracks

open Passage Cells

variable {a : Data} {x y s r k c L M C D : ℝ} {v q z : ℂ} {f g : ℂ → ℂ}

def pace (x k s : ℝ) := Real.exp (k*(s-x))

lemma pace_pos (x k s : ℝ) : 0 < pace x k s := Real.exp_pos _

lemma pace_one (hk : 0 ≤ k) (h : x ≤ s) : 1 ≤ pace x k s :=
  Real.one_le_exp_iff.mpr (mul_nonneg hk (sub_nonneg.mpr h))

lemma pace_le (hk : 0 ≤ k) (h : s ≤ y) : pace x k s ≤ pace x k y :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right h _) hk)

lemma pay (q : ℂ) (M k x y : ℝ) (hp : 0 ≤ M) :
    (∫ t in x..y, Real.exp (-q.re*(y-t)) * (M * (q.re+k) * pace x k t)) ≤
      M * pace x k y := by
  let P (t : ℝ) := M * Real.exp (-q.re*(y-t) + k*(t-x))
  have hd (t : ℝ) : HasDerivAt P
      (Real.exp (-q.re*(y-t)) * (M * (q.re+k) * pace x k t)) t := by
    have h := (((((hasDerivAt_id' t).const_sub y).const_mul (-q.re)).add
      (((hasDerivAt_id' t).sub_const x).const_mul k)).exp).const_mul M
    convert h using 1
    dsimp only [Pi.add_apply]
    rw [Real.exp_add,pace]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (Continuous.intervalIntegrable (by unfold pace; fun_prop) _ _)]
  have hy : P y = M * pace x k y := by simp [P,pace]
  rw [hy]
  exact sub_le_self _ (mul_nonneg hp (Real.exp_pos _).le)

lemma drive_bound (_hv : Slope a v) (hz : z ∈ triangle a x y) (hM : 0 ≤ M)
    (h : ∀ r ∈ Icc x z.re, ‖f (along z v r)‖ ≤ M * (q.re+k) * pace x k r) :
    ‖drive x v q f z‖ ≤ M * pace x k z.re := by
  refine le_trans ?_ (pay q M k x z.re hM)
  refine intervalIntegral.norm_integral_le_of_norm_le hz.1
    (Eventually.of_forall fun r hr => ?_) (Continuous.intervalIntegrable (by unfold pace; fun_prop) _ _)
  rw [loadTerm,norm_mul,kernel_norm]
  exact mul_le_mul_of_nonneg_left (h r ⟨hr.1.le,hr.2⟩) (Real.exp_pos _).le

lemma drive_fixed (hv : Slope a v) (hz : z ∈ triangle a x y) (hM : 0 ≤ M)
    (h : ∀ r ∈ Icc x z.re, ‖f (along z v r)‖ ≤ M*q.re) :
    ‖drive x v q f z‖ ≤ M := by
  simpa [pace] using drive_bound (x := x) (f := f) (k := 0) (q := q) hv hz hM
    (by simpa [pace] using h)

lemma drive_sub (hv : Slope a v) (hz : z ∈ triangle a x y)
    (hf : ContinuousOn f (triangle a x y)) (hg : ContinuousOn g (triangle a x y)) (q : ℂ) :
    drive x v q f z - drive x v q g z = drive x v q (fun u => f u - g u) z := by
  rw [drive,drive,← intervalIntegral.integral_sub (load_int hv hz hf q) (load_int hv hz hg q)]
  simp only [drive,loadTerm,mul_sub]

def freq (n : ℤ) := 1 + |(n:ℝ)|
lemma freq_one (n : ℤ) : 1 ≤ freq n := le_add_of_nonneg_right (abs_nonneg _)
lemma freq_pos (n : ℤ) : 0 < freq n := zero_lt_one.trans_le (freq_one n)
lemma freq_tail (n : ℤ) : freq n ^ 2 * sqTail n = 1 := by
  change freq n^2 * (1/freq n^2) = _
  rw [mul_one_div,div_self (pow_ne_zero _ (freq_pos n).ne')]

def rate (c L : ℝ) := L^2/c
lemma rate_nn (hc : 0 < c) (L : ℝ) : 0 ≤ rate c L := div_nonneg (sq_nonneg _) hc.le

lemma budget (hc : 0 < c) (L : ℝ) (n : ℤ) (hq : c*freq n^2 ≤ q.re) :
    2 * L * freq n ≤ q.re + rate c L := by
  apply (mul_le_mul_iff_right₀ hc).mp
  rw [mul_add,rate,mul_div_cancel₀ _ hc.ne']
  nlinarith [sq_nonneg (L-c*freq n),mul_le_mul_of_nonneg_left hq hc.le]

end Tracks
end DelayedHopf
