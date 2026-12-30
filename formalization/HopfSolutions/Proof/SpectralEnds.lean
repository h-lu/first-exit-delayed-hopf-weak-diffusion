module

public import HopfSolutions.Proof.SpectralFactors

/-! The two missing derivatives act only at the top of the projection. Estimate them in a smaller radius. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Spectral

open Tracks Cells Wiener

variable {a : Data} {η r s t b A B C D R L : ℝ} {f g u v : ℤ → ℂ} {p q : ℤ → ℝ}
variable {X : Space} {i j n : ℤ} {m k d : ℕ} {w z : ℂ} {F : Trace}
variable {χ χ₀ : ℝ} {U V : ℂ → Jet} {i₀ : Channel} {x y : ℝ}

def EndBound (a : Data) (η r A : ℝ) (X : Space) (f : ℤ → ℂ) :=
  ∀ n d, freq n^4 * ‖lift a η X f d n‖ * (r/2)^d ≤ A

def factor (a : Data) (r A : ℝ) (k : ℕ) :=
  4*‖a.Λ‖*(4/r)^k*A

lemma lost (h : EndBound a η r A X f) (hr : 0 < r) (hA : 0 ≤ A)
    (m d k : ℕ) (n : ℤ) (hw : ‖w‖ ≤ 4*‖a.Λ‖*freq n*4^d) :
    freq n * ‖w * omitted a η X m f (d+k) n‖ * (r/16)^d ≤
      factor a r A k * (1/2)^m * sqTail n := by
  have hp := freq_pos n
  have hs := sqTail_pos n
  unfold factor omitted
  by_cases hm : m < d+k
  · rw [ite_eq_left hm,norm_mul]
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw
        (norm_nonneg (lift a η X f (d+k) n))) hp.le) (pow_nonneg (show 0 ≤ r/16 by positivity) d)
    have hu := mul_le_mul (h n (d+k)) (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num) hm.le) (by positivity) hA
    have hv := mul_le_mul_of_nonneg_left hu (show 0 ≤ 4*‖a.Λ‖*(4/r)^k*sqTail n by positivity)
    apply hh.trans
    refine (le_of_eq ?_).trans (hv.trans_eq (by ring))
    change _ = 4*‖a.Λ‖*(4/r)^k*(1/freq n^2) * _
    have hx : (4/r)^k * ((r/2)^(d+k)*(1/2)^(d+k)) = (4:ℝ)^d*(r/16)^d := by
      rw [← mul_pow,← mul_pow,pow_add,mul_left_comm,← mul_pow,
        show 4/r*(r/2*(1/2)) = 1 by field_simp; norm_num,one_pow,mul_one]
      congr 1; ring
    calc
      _ = 4*‖a.Λ‖*freq n^2*‖lift a η X f (d+k) n‖*(4^d*(r/16)^d) := by ring
      _ = _ := by rw [← hx]; field_simp
  rw [ite_eq_right hm,Pi.zero_apply,mul_zero,norm_zero,mul_zero,zero_mul]
  positivity

def endsBound (a : Data) (r A : ℝ) :=
  (factor a r A 1 + factor a r A 2)*totalMass

lemma end_error (ha : a.Valid) (hn : 0 < N a η) (hh : Late.normal a η)
    (h : EndBound a η r A X f) (hr : 0 < r) (hA : 0 ≤ A) (m d : ℕ) :
    Estimate ((r/16)^d) (last a η X m f d) (endsBound a r A * (1/2)^m) := by
  let c := factor a r A 1 + factor a r A 2
  rw [endsBound,mul_right_comm]
  apply Estimate.hasSum (sqTail_sum.hasSum.mul_left (c*(1/2)^m)) (by positivity)
  intro n
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (norm_add_le ..) (freq_pos n).le) (by positivity)).trans
  unfold c
  rw [mul_add,add_mul,add_mul,add_mul]
  exact add_le_add (lost h hr hA m d 1 n (cross_bound ha hn hh n d))
    (lost h hr hA m d 2 n (second_bound ha hn hh n d))

end Spectral
end DelayedHopf
