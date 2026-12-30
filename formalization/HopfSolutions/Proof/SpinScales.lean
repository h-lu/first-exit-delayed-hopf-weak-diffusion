module

public import HopfSolutions.Proof.SpinThreshold

/-! Fixed constants and smallness conditions for the post-threshold evolution. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Spin

open Tracks Spectral Passage Growth
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X : Space} {u : Trajectory} {i : Channel} {j n : ℤ} {d m : ℕ} {S : Finset ℤ}
variable {P Q J W : Jet} {U V : ℝ → Jet} {I : Set ℝ} {f g : ℕ → ℂ}

open Fast Band
variable {T₁ ε δ H L₀ A₀ B₀ K₀ : ℝ} {ζ : ℂ} {F : Fast.System}
variable {Y Z : ℝ → Jet} {q : ℝ → ℂ}
variable {α β₀ γ e d₀ d₁ v₀ : ℝ} {ξ ζ₀ z₀ z₁ c₀ c₁ : ℂ}
variable {V₀ : Variations} {I₀ : Set ℝ} {S₀ : Finset ℤ}

def backCost (a : Data) (K v : ℝ) :=
  4*cond a*(5*(a.B+4*(v⁻¹)^2)+2*K)+factor a K

def boundCost (a : Data) (K M v : ℝ) :=
  (16*Amplify.price₀ a K M + 24*K)*Amplify.charge a.p (backCost a K v)

lemma back_nn (ha : a.Valid) (hk : 0 ≤ K) (v) : 0 ≤ backCost a K v := by
  have := ha.B_pos
  have := cond_pos ha
  exact add_nonneg (by positivity) (factor_nn ha hk)

structure Ready (a : Data) (K M v α η : ℝ) : Prop where
  before : Amplify.Scale a K M α η
  cap : plateau a η ≤ 2
  phase : ∀ χ, |χ| ≤ angle a → Margin a η χ (K*√η)
  short : η^(α/2)*terminal η ≤ 1
  improve : boundCost a K M v*η^α < η^(α/2)

lemma ready (ha : a.Valid) (hk : 0 < K) (hm : 0 ≤ M) (hα : α ∈ Ioc 0 (1/4)) (v) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), Ready a K M v α η := by
  filter_upwards [eta_small,Amplify.scale a hk hm hα,margin_eventually ha K,
    (Logistic.plateau_tendsto a).eventually_le_const (ha.p_lt_one.trans_le one_le_two),
    (log_time (half_pos hα.1)).eventually_le_const zero_lt_one,
    (Logistic.scale_mul (half_pos hα.1) (boundCost a K M v)).eventually_lt_const zero_lt_one]
    with η he h₀ h₁ h₂ h₃ h₄
  have hp := he.1
  refine ⟨h₀,h₂,h₁,(mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (Real.rpow_nonneg hp.le _)).trans h₃,?_⟩
  have hh := mul_lt_mul_of_pos_right h₄ (Real.rpow_pos_of_pos hp (α/2))
  rw [mul_assoc,← Real.rpow_add hp,add_halves,one_mul] at hh
  exact hh

lemma hierarchy (he : η ∈ Ioc (0:ℝ) 1) (hα : α ∈ Ioc 0 (1/4)) :
    η ≤ √η ∧ √η ≤ η^α ∧ η^α ≤ η^(α/2) ∧ η^(α/2) ≤ 1 := by
  have hv {x y : ℝ} (hy : y ≤ x) := Real.rpow_le_rpow_of_exponent_ge he.1 he.2 hy
  rw [Real.sqrt_eq_rpow]
  exact ⟨by simpa using hv (show (1:ℝ)/2 ≤ 1 by norm_num),
    hv (by linarith [hα.2]),hv (by linarith [hα.1]),
    Real.rpow_le_one he.1.le he.2 (half_pos hα.1).le⟩

end Spin
end DelayedHopf
