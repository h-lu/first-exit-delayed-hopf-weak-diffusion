module

public import HopfSolutions.Proof.LogisticPeak

/-! The starting size and the fixed small threshold in physical time. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Logistic

variable {a : Data} {b : Setup} {η χ χ₀ c h k K B v p P ρ s t y z x r l M D w : ℝ}
variable {X : Space} {u : Trajectory} {e : Extraction} {d : ℕ} {V : Variations}

structure Timing (p η x v t B : ℝ) : Prop where
  size : 0 < x
  pos : 0 < t
  bound : t ≤ B*L η
  reach : x*Real.exp (p*t) = v

lemma Timing.translated (ht : Timing p η x v t B) (s) :
    x*Real.exp (p*s) = v*Real.exp (p*(s-t)) := by
  rw [← ht.reach,mul_assoc,← Real.exp_add,show p*t+p*(s-t) = p*s by ring]

lemma Timing.before (ht : Timing p η x v t B) (hp : 0 < p) (hs : s ≤ t) :
    x*Real.exp (p*s) ≤ v := by
  rw [← ht.reach]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs hp.le)) ht.size.le

def cap (p c D v : ℝ) := (|Real.log (v/c)| + (8/3 + D)) / p

lemma cap_pos (hp : 0 < p) (hD : 0 < D) (c v) : 0 < cap p c D v := by
  unfold cap
  positivity

lemma timing (hp : 0 < p) (he : 0 < η) (hl : 1 ≤ L η)
    (hc : 0 < c) (hy : c*η^D ≤ y) (hv : η^(8/3:ℝ)*y < v) :
    Timing p η (η^(8/3:ℝ)*y) v (Real.log (v/(η^(8/3:ℝ)*y))/p) (cap p c D v) := by
  have hy' := (mul_pos hc (Real.rpow_pos_of_pos he D)).trans_le hy
  have hx := mul_pos (Real.rpow_pos_of_pos he (8/3:ℝ)) hy'
  have hv' := hx.trans hv
  refine ⟨hx,div_pos (Real.log_pos ((one_lt_div hx).mpr hv)) hp,?_,?_⟩
  · rw [cap,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hp]
    have hs := Real.log_le_log (mul_pos hc (Real.rpow_pos_of_pos he D)) hy
    rw [Real.log_mul hc.ne' (Real.rpow_pos_of_pos he D).ne',Real.log_rpow he] at hs
    rw [Real.log_div hv'.ne' hx.ne',Real.log_mul (Real.rpow_pos_of_pos he _).ne' hy'.ne',
      Real.log_rpow he]
    have hz := (le_abs_self (Real.log (v/c))).trans
      (le_mul_of_one_le_right (abs_nonneg _) hl)
    rw [Real.log_div hv'.ne' hc.ne'] at hz ⊢
    rw [L_eq] at hz ⊢
    linarith only [hs,hz]
  · rw [mul_div_cancel₀ _ hp.ne',Real.exp_log (div_pos hv' hx),mul_div_cancel₀ _ hx.ne']

theorem threshold (ha : a.Valid) (hs : SignalBounds a b χ₀ d)
    (hc : 0 < c) (K D : ℝ) (hv : 0 < v) (V : Variations) :
    Uniform a χ₀ fun η χ u => ∀ X ∈ sublevel a η b.g₀, Usable a b η χ u V X c K D →
      Timing a.p η (seed a b η χ u X) v (thresholdTime a b η χ u X v) (cap a.p c D v) := by
  obtain ⟨_,M,_,_,h⟩ := hs
  filter_upwards [self_mem_nhdsWithin,tendsto_L.eventually (eventually_ge_atTop 1),
    h,(scale_mul (by norm_num : (0:ℝ) < 8/3) M).eventually_lt_const hv]
      with η he hl hη hM χ hχ u hu X hx hX
  have he' : 0 < η := he
  rw [mul_comm] at hM
  exact timing ha.p_pos he' hl hc hX.1 ((mul_le_mul_of_nonneg_left
    ((hη _ hχ _ hu).1 X hx).1 (by positivity)).trans_lt hM)

end Logistic
end DelayedHopf
