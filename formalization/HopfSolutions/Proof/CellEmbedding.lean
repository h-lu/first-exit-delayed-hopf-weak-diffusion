module

public import HopfSolutions.Proof.CellEnvelope

/-! Losing half an exponential width absorbs the polynomial weight uniformly around zero and ±N. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Cells


variable {a : Data} {η r s x : ℝ}

def embed (s : ℝ) := (2*(1+8/s))^4

lemma embed_pos (hs : 0 < s) : 0 < embed s := by unfold embed; positivity

lemma exp_weight (hs : 0 < s) (hx : 0 ≤ x) :
    (2*(1+x))^4 ≤ embed s*Real.exp (s/2*x) := by
  have hh : x ≤ 8/s * Real.exp (s/8*x) := by
    have he := Real.add_one_le_exp (s/8*x)
    rw [div_mul_eq_mul_div,le_div_iff₀ hs]
    linarith
  have h₁ : 1+x ≤ (1+8/s)*Real.exp (s/8*x) := by
    rw [add_mul,one_mul]
    exact add_le_add (Real.one_le_exp (by positivity)) hh
  have h₂ := pow_le_pow_left₀ (show 0 ≤ 2*(1+x) by positivity)
    (mul_le_mul_of_nonneg_left h₁ zero_le_two) 4
  rw [← mul_assoc 2,mul_pow (2*(1+8/s)),← Real.exp_nat_mul] at h₂
  convert h₂ using 1
  unfold embed
  push_cast
  ring_nf

lemma exp_in_E (hs : 0 < s) (hr : r ∈ Icc 0 (s/2))
    {j : ℤ} (hd : depth a η j ≤ x) (ht : radius a η j ≤ 2*(1+x)) :
    Real.exp (-s*x) ≤ embed s * E a η r j := by
  have hx := (depth_nonneg ..).trans hd
  have hR := radius_pos a η j
  have hu := (pow_le_pow_left₀ hR.le ht 4).trans (exp_weight hs hx)
  have he := embed_pos hs
  rw [E,bare,← div_eq_mul_one_div,← mul_div_assoc,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ he.le
  rw [Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hd hr.1,mul_le_mul_of_nonneg_right hr.2 hx]

lemma base_in_E (ha : a.Valid) (hn : 0 < N a η) (hr : r ∈ Icc 0 (a.σ/2)) (j : ℤ) :
    Contour.base a j ≤ embed a.σ * E a η r j := by
  exact (div_le_self (Real.exp_pos _).le
    (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _)))).trans
      (exp_in_E ha.σ_pos hr (depth_zero hn j) (radius_center hn j))

lemma peak_in_E (ha : a.Valid) (hn : 0 < N a η) (hr : r ∈ Icc 0 (a.σ/2)) (j : ℤ) :
    Contour.D a η j ≤ embed a.σ * E a η r j :=
  exp_in_E ha.σ_pos hr (radius_peak hn j).1 (radius_peak hn j).2

def alg := 32*totalMass^2
lemma alg_pos : 0 < alg := by have := totalMass_pos; unfold alg; positivity

lemma E_major (ha : a.Valid) (hn : 0 < N a η) (hr : r ∈ Icc 0 (a.σ/2))
    {b : ℝ} (he : 0 < η) (z : ℂ) (j : ℤ) :
    Contour.packet a η b z j ≤
      Contour.P a η j + embed a.σ*Contour.F a η b z * E a η r j := by
  rw [Contour.packet,mul_right_comm (embed _),mul_comm _ (Contour.F ..)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (peak_in_E ha hn hr j)
    (Contour.F_pos he ..).le)

end Cells
end DelayedHopf
