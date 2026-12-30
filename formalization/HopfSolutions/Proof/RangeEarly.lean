module

public import HopfSolutions.Proof.RangeScale

/-! The early error estimate for an arbitrary prescribed bound on the phase. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Iteration


open Cells Contour
variable {a : Data} {η b e r C H : ℝ} {χ : ℝ} {u : Trace}

lemma beta_range (h : |χ| ≤ H) : ‖-beta χ‖ ≤ 2*(1+H) := by
  rw [norm_neg]
  apply (norm_add_le (1:ℂ) (Complex.I*χ)).trans
  rw [norm_mul,norm_one,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  linarith [abs_nonneg χ]

lemma Ball.range_correct (ha : a.Valid) (h : Early a η b e C) (hr : r ∈ Icc 0 (a.σ/2))
    (hu : Ball a η b e r (size a C) u) (hf : Regular (wedge a b e) u) (hc : |χ| ≤ H) :
    Ball a η b e r ((1+H)*error a C*η) (response a η (-beta χ) u) := by
  have hp : 0 < 1+H := by linarith [abs_nonneg χ]
  let γ := -beta χ/((1+H:ℝ):ℂ)
  have hg : ‖γ‖ ≤ 2 := by
    unfold γ
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le,div_le_iff₀ hp]
    exact beta_range hc
  have he : -beta χ = ((1+H:ℝ):ℂ)*γ :=
    (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')).symm
  intro z hz j
  rw [response_mul _ _ _ _ _ _ _ _ he,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le,
    mul_assoc (1+H),mul_assoc (1+H)]
  exact mul_le_mul_of_nonneg_left (hu.correct ha h hr (size_pos a h.pos).le hf hg z hz j) hp.le

lemma Early.range_enclose (ha : a.Valid) (h : Early a η b e C)
    (hr : r ∈ Icc 0 (a.σ/2)) (hu : Ball a η b e r (size a C) u)
    (hf : Regular (wedge a b e) u) (hc : |χ| ≤ H) (hs : (1+H)*error a C*η ≤ 1) :
    Ball a η b e r (size a C) (picard a η (-beta χ) u) := by
  intro z hz j
  apply (norm_add_le_of_le (h.linear ha hr z hz j)
    (hu.range_correct ha h hr hf hc z hz j)).trans
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl hs)
    (envelope_pos h.small.1 ..).le

end Iteration
end DelayedHopf
