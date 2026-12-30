module

public import HopfSolutions.Proof.SatFade

/-! Late comparison with a small coefficient on both the sensitivity and the background. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Saturate

open Tracks Spectral Passage Growth
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X : Space} {u : Trajectory} {i : Channel} {j n : ℤ} {d m : ℕ} {S : Finset ℤ}
variable {P Q J W : Jet} {U V : ℝ → Jet} {I : Set ℝ} {f g : ℕ → ℂ}

open Fast Band
variable {T₁ ε δ H L₀ A₀ B₀ K₀ : ℝ} {ζ : ℂ} {F : Fast.System}
variable {Y Z : ℝ → Jet} {q : ℝ → ℂ}
variable {α β₀ γ e d₀ d₁ v₀ : ℝ} {ξ ζ₀ z₀ z₁ c₀ c₁ : ℂ}
variable {V₀ : Variations} {I₀ : Set ℝ} {S₀ : Finset ℤ}

open Amplify
variable {Z h h₀ g₀ C C₀ C₁ C₅ B₁ K₁ M₁ D₀ ρ₀ ι : ℝ}
variable {C₆ : Covers}

def latePrice (A K B p v : ℝ) := ((1+2*A)*(1+K)+B)*(1+weightCost p v)

lemma late_bound_sq (he : η ∈ Ioc 0 1) (hα : α ∈ Ioc 0 (1/4))
    (hp : 0 < p) (hv : 0 < v) (hk : 0 ≤ K) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hw : Spin.fall p l ≤ weightCost p v*D)
    (hz : ‖ξ‖+‖ζ‖ ≤ 1+2*A)
    (hu : ‖ξ-ζ‖ ≤ η^2 + K*√η*Real.exp (-(3*p/2)*l))
    (hc : |‖ζ‖^2-w| ≤ B*(η^α*Spin.fall p l + η*√η)) :
    |‖ξ‖^2-w| ≤ latePrice A K B p v*η^α*(D+η) := by
  have hη := he.1
  have hA := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hz
  have hx := Spin.hierarchy he hα
  have hf := Spin.fall_pos p l
  have hw' := weightCost_pos hp hv
  have h₁ : η*√η ≤ η^α*η := by
    rw [mul_comm η]
    exact mul_le_mul_of_nonneg_right hx.2.1 hη.le
  have h₂ : η^2 ≤ η^α*(Spin.fall p l+η) := by
    rw [sq]
    exact mul_le_mul (hx.1.trans hx.2.1) (le_add_of_nonneg_left hf.le) hη.le (by positivity)
  have h₃ := (fade hη p l).trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge hη he.2 hα.2) (by positivity))
  rw [mul_assoc K] at hu
  have h₄ := hu.trans (add_le_add h₂ (mul_le_mul_of_nonneg_left h₃ hk))
  have h₅ := (power_diff ..).trans (mul_le_mul hz h₄ (norm_nonneg _) hA)
  have h₆ := hc.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h₁) hB)
  apply (abs_sub_le _ (‖ζ‖^2) _).trans
  apply (add_le_add h₅ h₆).trans
  have h₇ : Spin.fall p l+η ≤ (1+weightCost p v)*(D+η) := by
    linarith only [hw,hD,mul_nonneg hw'.le hη.le]
  have h₈ := mul_le_mul_of_nonneg_left h₇
    (show 0 ≤ ((1+2*A)*(1+K)+B)*η^α by positivity)
  unfold latePrice
  linarith only [h₈]

end Saturate
end DelayedHopf
