module

public import HopfSolutions.Proof.SpinIntegrate
public import HopfSolutions.Proof.AmpAdvance
public import HopfSolutions.Proof.LogisticTail

/-! Uniform smallness for the rotating comparison and a fixed allowed range of phases. -/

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

lemma log_time (hα : 0 < α) :
    Tendsto (fun η : ℝ => η^α*(terminal η+1)) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_log_mul_rpow_nhdsGT_zero (half_pos hα)
  have hh : Tendsto (fun η : ℝ => η^α+(Real.log η*η^(α/2))^2)
      (𝓝[>] 0) (𝓝 0) := by simpa using (Logistic.scale_pow hα).add (h.pow 2)
  apply hh.congr'
  filter_upwards [eta_small] with η he
  rw [terminal,L_eq,neg_sq,mul_pow,← Real.rpow_mul_natCast he.1.le]
  norm_num
  ring

def angle (a : Data) := min 1 (a.p/(32*cond a))

lemma angle_pos (ha : a.Valid) : 0 < angle a :=
  lt_min zero_lt_one (div_pos ha.p_pos (mul_pos (by norm_num) (cond_pos ha)))

lemma angle_one (hc : |χ| ≤ angle a) : |χ| ≤ 1 := hc.trans (min_le_left ..)

lemma margin_eventually (ha : a.Valid) (K) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ χ, |χ| ≤ angle a → Margin a η χ (K*√η) := by
  have hh : Tendsto (fun η => 4*cond a*(heatCost₀ a η + K*√η)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((heat_zero ha).add (Fast.sqrt_zero.const_mul K)).const_mul (4*cond a)
  filter_upwards [hh.eventually_le_const (div_pos ha.p_pos (by norm_num : (0:ℝ) < 4))]
    with η he χ hc
  have hp := cond_pos ha
  have h₁ := (le_div_iff₀ (by positivity : 0 < 32*cond a)).mp (hc.trans (min_le_right ..))
  unfold Margin
  linarith only [he,h₁]

end Spin
end DelayedHopf
