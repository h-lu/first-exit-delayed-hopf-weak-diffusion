module

public import HopfSolutions.Proof.PDEBarrier
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import HopfSolutions.Proof.ArcAnalyticIntegral

/-! A smooth exponential weight vanishing at both ends of a finite interval. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace LocalPDE

open DampingEnergy
variable {a : Data} {b : Setup} {η χ χ₀ δ γ ε A B C D M K L l r s t x y R H q h : ℝ}
variable {u v w g f : ℝ → ℂ} {P Q U V : ℝ → ℝ → ℂ} {X : Space} {u₀ : Trajectory}

def decay (δ x : ℝ) := (Real.cosh (x/δ))⁻¹
def cutoff (δ r x : ℝ) := decay δ x - decay δ r
def slope (δ x : ℝ) := -Real.sinh (x/δ) / Real.cosh (x/δ)^2

lemma decay_pos (δ x : ℝ) : 0 < decay δ x := inv_pos.mpr (Real.cosh_pos _)
lemma decay_le (δ x : ℝ) : decay δ x ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh _)

lemma decay_exp (δ x : ℝ) : decay δ x ≤ 2*Real.exp (-x/δ) := by
  rw [decay,Real.cosh_eq,neg_div,Real.exp_neg,← div_eq_mul_inv]
  have hp := Real.exp_pos (x/δ)
  have hm := Real.exp_pos (-(x/δ))
  field_simp
  linarith

lemma slope_bound (δ x : ℝ) : |slope δ x| ≤ decay δ x := by
  have hh := Real.cosh_pos (x/δ)
  rw [slope,abs_div,abs_neg,abs_of_pos (sq_pos_of_pos hh),decay]
  field_simp
  rw [Real.abs_sinh,← Real.cosh_abs (x/δ)]
  exact (Real.sinh_lt_cosh _).le

lemma cutoff_range (hx : x ∈ Icc (-r) r) (δ : ℝ) :
    cutoff δ r x ∈ Icc 0 (decay δ x) := by
  refine ⟨sub_nonneg.mpr ?_,sub_le_self _ (decay_pos ..).le⟩
  apply inv_anti₀ (Real.cosh_pos _)
  rw [Real.cosh_le_cosh,abs_div,abs_div]
  exact div_le_div_of_nonneg_right ((abs_le.mpr hx).trans (le_abs_self _)) (abs_nonneg _)

lemma cutoff_deriv (hδ : 0 < δ) (r x : ℝ) :
    HasDerivAt (cutoff δ r) (slope δ x / δ) x := by
  have hc := Real.cosh_pos (x/δ)
  convert (((((hasDerivAt_id' x).div_const δ).cosh).inv hc.ne').sub_const (decay δ r)) using 1
  · rfl
  unfold slope
  field_simp

lemma vanish (δ r : ℝ) : cutoff δ r (-r) = 0 ∧ cutoff δ r r = 0 := by
  simp [cutoff,decay,neg_div]

lemma cutoff_cont (δ r : ℝ) : Continuous (cutoff δ r) :=
  (show Continuous (decay δ) from
    (Real.continuous_cosh.comp (continuous_id.div_const δ)).inv₀ (fun _ => (Real.cosh_pos _).ne')).sub continuous_const

lemma slope_cont (δ : ℝ) : Continuous (slope δ) := by
  unfold slope
  exact (Real.continuous_sinh.comp (continuous_id.div_const δ)).neg.div
    ((Real.continuous_cosh.comp (continuous_id.div_const δ)).pow 2)
    (fun _ => pow_ne_zero _ (Real.cosh_pos _).ne')

end LocalPDE
end DelayedHopf
