module

public import HopfSolutions.Proof.ModSplit

/-! A common fourth angular moment for the last Taylor rows of the shifted initial field. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Modulated

open Tracks Cells Wiener Spectral
variable {a : Data} {η r s b A B C D R L χ χ₀ K : ℝ} {f g u v : ℤ → ℂ} {p q : ℤ → ℝ}
variable {X : Space} {i j l n : ℤ} {m k d : ℕ} {w z t e : ℂ} {F : Trace}
variable {U V : ℂ → Jet} {i₀ : Channel} {x y : ℝ}
lemma envelope_end (h : Envelope a η r K f) (hr : 0 < r) (X : Space) :
    EndBound a η r (K * Initial.mass r) X f := by
  intro n d
  have hk := h.pos
  change freq n^4 * ‖bandTaylor a η (fun _ => f) 0 X n d‖ * (r/2)^d ≤ _
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left (Section.norm_band a η (fun _ => f) 0 X n d (half_pos hr).le) (by positivity)).trans
  rw [Finset.mul_sum]
  have hh := (Initial.decay_sum (half_pos hr)).sum_le_tsum (offsets a η)
    (fun j _ => (Initial.decay_pos _ _).le)
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (show 0 ≤ K by positivity))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have ht := h.point (n*N a η+j)
  rw [E_at hj] at ht
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le)
    (show 0 ≤ freq n ^4 by positivity)).trans
  let s := 1+|(n:ℝ)|+|(j:ℝ)|
  have hs : 0 < s := by unfold s; positivity
  have hn : freq n ≤ s := le_add_of_nonneg_right (abs_nonneg _)
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (freq_pos n).le hn 4) (by positivity)).trans
  rw [← Initial.half_decay,Initial.decay]
  unfold s at *
  exact le_of_eq (by field_simp)

end Modulated
end DelayedHopf
