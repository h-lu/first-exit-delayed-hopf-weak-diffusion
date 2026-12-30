module

public import HopfSolutions.Proof.RadialIntegral

/-! Uniform control of the comparison weights by the derivative of the radial potential. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Radial

open Passage Tracks Scaled Modal
open DelayedHopf.Growth hiding amp

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ R₀ x y w s u L M D : ℝ}
variable {t z c : ℂ} {Z : ℝ → ℂ} {f g h : ℝ → ℝ} {F : Frame} {I : Set ℝ}

def factor (a : Data) (b : Setup) := 1+b.Rstar*span a + b.κ*2^(5/4:ℝ)

lemma factor_pos (h : Room a b η) : 0 < factor a b := by
  have := h.Rpos
  have := h.spare
  have := span_pos h.valid
  unfold factor; positivity

lemma weight_le (h : Room a b η) (hr : Range η r)
    (hw : w ≤ b.Rstar*η*span a + b.κ*(2:ℝ)^(5/4:ℝ)*r^(5/4:ℝ)) :
    weight η w r ≤ factor a b * sumWeight η r := by
  have hp := hr.rp
  have hv := basic hr
  have hh := terms hr
  have hu : Field.weight η r ≤ sumWeight η r := add_le_add
    (Real.rpow_le_rpow_of_exponent_ge hp hr.cap (by norm_num : (1:ℝ)/4 ≤ 1/3)) le_rfl
  have he : η/r ≤ sumWeight η r := (Field.weight_ratio hr.ep hr.small).trans hu
  have ht : r^(1/4:ℝ) ≤ sumWeight η r := le_add_of_nonneg_right hh.2.1
  have hf := mul_le_mul_of_nonneg_left he (mul_pos h.Rpos (span_pos h.valid)).le
  have hg := mul_le_mul_of_nonneg_left ht (mul_nonneg h.spare (by positivity :
    0 ≤ (2:ℝ)^(5/4:ℝ)))
  apply (add_le_add hu (div_le_div_of_nonneg_right hw hp.le)).trans
  rw [show r^(5/4:ℝ) = r^(1/4:ℝ)*r by rw [← Real.rpow_add_one hp.ne']; norm_num,
    ← mul_assoc (b.κ * _),add_div,mul_div_cancel_right₀ _ hp.ne']
  unfold factor
  simp only [div_eq_mul_inv] at hf ⊢
  linarith only [hf,hg]

lemma clear_rate (ha : a.Valid) (hz : 0 < ‖z‖)
    (hn : 0 ≤ (a.Λ*z).re ∨ 0 ≤ (a.Λ*conj z).re) :
    rayRate z ≤ speed 1 z/‖z‖ + (4/a.p^2)*(bend 1 z/‖z‖) := by
  rcases hn with h|h
  · exact ray_le ha hz h
  have ht := ray_le ha (by rwa [Complex.norm_conj] : 0 < ‖conj z‖) h
  simpa [rayRate,bend,speed,Complex.div_re,← Complex.sq_norm] using ht

def allowance (a : Data) (b : Setup) (K : ℝ) := rateCost K * factor a b + 4/a.p^2

lemma allowance_pos (h : Room a b η) (hk : 0 < K) : 0 < allowance a b K :=
  add_pos_of_pos_of_nonneg (mul_pos (rate_pos hk) (factor_pos h)) (by positivity)

lemma upper_rate (h : Room a b η) (hk : 0 < K) (hz : Range η ‖z‖)
    (hn : 0 ≤ (a.Λ*z).re ∨ 0 ≤ (a.Λ*conj z).re)
    (hw : weight η w ‖z‖ ≤ factor a b * sumWeight η ‖z‖)
    (hd : (sumWeight η ‖z‖ + bend 1 z)/‖z‖ ≤ D) :
    rayRate z - speed 1 z/‖z‖ + rateCost K * (weight η w ‖z‖ / ‖z‖) ≤ allowance a b K * D := by
  have hv := sub_le_iff_le_add'.mpr (clear_rate h.valid hz.rp hn)
  have ht := (basic hz).1.1
  have hb := bend_nn 1 z
  have hh := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hw hz.rp.le)
    (rate_pos hk).le
  apply (add_le_add hv hh).trans
  unfold allowance
  rw [add_mul,add_comm (_ * D)]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_right (le_add_of_nonneg_left ht) hz.rp.le).trans hd)
      (by positivity)
  rw [mul_div_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((div_le_div_of_nonneg_right (le_add_of_nonneg_right hb) hz.rp.le).trans hd)
    (mul_pos (rate_pos hk) (factor_pos h)).le

end Radial
end DelayedHopf
