module

public import HopfSolutions.Proof.FastScalar

/-! An integrable first-moment gain for all forward harmonics and a backward bound at zero. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Fast

open Tracks Passage Spectral
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ x y s t T A M D : ℝ}
variable {z c : ℂ} {I : Set ℝ} {i : Channel} {X : Space} {m d : ℕ} {n : ℤ}
variable {J P Q : Jet} {U V W : ℝ → Jet} {p q : ℤ → ℝ}

def weight (K t s : ℝ) := 2 + K*(t-s)^(-(1/2):ℝ)
def forward (K T : ℝ) := (2+2*K)*(T+1)
def charge (K T : ℝ) := forward K T + T

lemma weight_nn (hk : 0 ≤ K) (h : s ≤ t) : 0 ≤ weight K t s := by
  have := sub_nonneg.mpr h
  unfold weight
  positivity

lemma singular_int (t : ℝ) :
    IntervalIntegrable (fun s => (t-s)^(-(1/2):ℝ)) volume 0 t := by
  simpa only [sub_self,sub_zero] using
    (intervalIntegral.intervalIntegrable_rpow' (a := t) (b := 0)
      (by norm_num : (-1:ℝ) < -(1/2))).comp_sub_left t

lemma weight_int (K t : ℝ) : IntervalIntegrable (weight K t) volume 0 t :=
  intervalIntegrable_const.add ((singular_int t).const_mul K)

lemma weight_cost (hk : 0 ≤ K) (ht : t ∈ Icc 0 T) :
    (∫ s in (0:ℝ)..t, weight K t s) ≤ forward K T := by
  unfold weight forward
  rw [intervalIntegral.integral_add intervalIntegrable_const ((singular_int t).const_mul K),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun s => s^(-(1/2):ℝ)),sub_zero,sub_self,
    integral_rpow (Or.inl (by norm_num)),show -(1/2:ℝ)+1=1/2 by norm_num,
    Real.zero_rpow (by norm_num),← Real.sqrt_eq_rpow]
  have hs : √t ≤ T+1 :=
    Real.sqrt_le_iff.mpr ⟨by linarith [ht.1,ht.2], by nlinarith [ht.1,ht.2]⟩
  linarith only [ht.2,mul_le_mul_of_nonneg_left hs hk]

structure Heat (q₀ : Channel → ℤ → ℂ) (K : ℝ) : Prop where
  one : 1 ≤ K
  backward : ∀ i, (q₀ i 0).re ≤ 0
  stable : ∀ i n, n ≠ 0 → 0 ≤ (q₀ i n).re
  gap : ∀ i n, 2 < freq n → freq n^2 ≤ K*(q₀ i n).re

variable {q₀ : Channel → ℤ → ℂ}

lemma Heat.forward_le (h : Heat q₀ K) (i : Channel) (hn : n ≠ 0) (hs : s < t) :
    freq n * ‖Tracks.kernel (q₀ i n) t s‖ ≤ weight K t s := by
  have hp := h.stable i n hn
  have hk := h.one
  have hx := sub_pos.mpr hs
  by_cases hl : freq n ≤ 2
  · exact (mul_le_of_le_one_right (freq_pos _).le (Tracks.kernel_bound hp hs.le)).trans
      (hl.trans (le_add_of_nonneg_right (by positivity)))
  apply le_trans _ (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2))
  rw [Tracks.kernel_norm,neg_mul,Real.exp_neg,Real.rpow_neg hx.le,← Real.sqrt_eq_rpow,
    ← div_eq_mul_inv,← div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) (Real.sqrt_pos.mpr hx)]
  have h1 : (freq n * √(t-s))^2 ≤ K * ((q₀ i n).re * (t-s)) := by
    rw [mul_pow,Real.sq_sqrt hx.le,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.gap i n (lt_of_not_ge hl)) hx.le
  have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((q₀ i n).re*(t-s)))
    (zero_le_one.trans hk)
  nlinarith only [h1,h2,hk,sq_nonneg (freq n * √(t-s)-1/2)]

lemma Heat.back_le (h : Heat q₀ K) (i) (hst : t ≤ s) :
    ‖Tracks.kernel (q₀ i 0) t s‖ ≤ 1 := by
  rw [Tracks.kernel_norm,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr (h.backward i)) (sub_nonpos.mpr hst)

end Fast
end DelayedHopf
