module

public import HopfSolutions.Proof.SatLink
public import HopfSolutions.Proof.EnergyYoung

/-! A small multiple of the logistic sensitivity plus a first-order background at early times. -/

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

def allowance (K δ : ℝ) := 1+K^2+(4*K)^2/(δ/4)

lemma allowance_pos (K : ℝ) (hd : 0 < δ) : 0 < allowance K δ := by
  unfold allowance
  positivity

lemma power_diff (ξ ζ : ℂ) :
    |‖ξ‖^2-‖ζ‖^2| ≤ (‖ξ‖+‖ζ‖)*‖ξ-ζ‖ := by
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le ..) (by positivity)

lemma early_bound_sq (he : 0 < η) (hk : 0 ≤ K) (hd : 0 < δ)
    (h₁ : e ≤ 1) (h₂ : 3*e ≤ δ/8)
    (hz : ‖ζ‖ ≤ w) (hx : ‖ξ-ζ‖ ≤ K*√η + e*w)
    (hw : w^2 ≤ 4*D) :
    |‖ξ‖^2-‖ζ‖^2| ≤ δ*D + allowance K δ*η := by
  have hp := (norm_nonneg _).trans hz
  have hh : ‖ξ‖ + ‖ζ‖ ≤ 3*w+K*√η := by
    linarith only [hz,hx,norm_le_norm_sub_add ξ ζ,mul_le_of_le_one_left hp h₁]
  apply (power_diff ..).trans
  apply (mul_le_mul hh hx (norm_nonneg _) (by positivity)).trans
  have hy := DampingEnergy.young (show 0 < δ/4 by positivity) (4*K*√η) w
  rw [mul_pow,Real.sq_sqrt he.le] at hy
  unfold allowance
  rw [add_mul (1+K^2),div_mul_eq_mul_div]
  linarith only [hy,he,mul_le_mul_of_nonneg_right h₂ (sq_nonneg w),
    mul_le_mul_of_nonneg_left hw hd.le,
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hp h₁)
      (show 0 ≤ K*√η by positivity),congrArg (fun y => K^2*y) (Real.sq_sqrt he.le)]

end Saturate
end DelayedHopf
