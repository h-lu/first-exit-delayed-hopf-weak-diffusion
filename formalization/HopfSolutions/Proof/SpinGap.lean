module

public import HopfSolutions.Proof.SpinScales

/-! Exponential approach to the plateau after the reference ray reaches a fixed level. -/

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

lemma at_delay (hv : Logistic.ray p y x = v) (t) :
    Logistic.ray p y t = v * Real.exp (p*(t-x)) := by
  rw [← hv,Logistic.ray,Logistic.ray,mul_assoc,← Real.exp_add,
    show p*x+p*(t-x)=p*t by ring]

lemma gap_estimate (hP : 0 < B) (hu : B ≤ 2) (hv : 0 < v)
    (hx : Logistic.ray p ‖ζ‖ x = v) (χ t) :
    |B-‖Logistic.model p B χ ζ t‖^2| ≤ 4*(v⁻¹)^2 * fall p (t-x) := by
  rw [Logistic.model_sq hP,at_delay hx]
  apply (Logistic.gap_bound hP (mul_pos hv (Real.exp_pos _))).trans
  rw [mul_inv,mul_pow,← mul_assoc,← Real.exp_neg,sq (Real.exp _),← Real.exp_add,
    show -(p*(t-x)) + -(p*(t-x)) = -2*p*(t-x) by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show B^2 ≤ 4 by nlinarith only [hP,hu]) (sq_nonneg _)) (Real.exp_pos _).le

lemma at_plateau (ha : a.Valid) (he : 0 < η) (hp : plateau a η ≤ 2)
    (hv : 0 < v) (hx : Logistic.ray a.p ‖ζ‖ x = v) (χ t) :
    |a.p-‖Logistic.model a.p (plateau a η) χ ζ t‖^2| ≤
      a.B*η + 4*(v⁻¹)^2 * fall a.p (t-x) := by
  have hh := gap_estimate (ha.plateau_pos he) hp hv hx χ t
  apply (abs_sub_le _ (plateau a η) _).trans
  apply add_le_add _ hh
  rw [abs_sub_comm,abs_of_pos (sub_pos.mpr (ha.plateau_gt he)),plateau,
    add_sub_cancel_left]

lemma model_cap (hP : 0 < B) (hu : B ≤ 2) (p χ ζ t) :
    ‖Logistic.model p B χ ζ t‖ ≤ 2 := by
  have hh : ‖Logistic.model p B χ ζ t‖^2 ≤ 2 := by
    rw [Logistic.model_sq hP]
    exact (Logistic.curve_upper hP _).le.trans hu
  nlinarith only [hh]


lemma rate_le (ha : a.Valid) (hk : 0 ≤ K) (he : η ∈ Ioc 0 1)
    (hr : Ready a K M v α η) (hv : 0 < v) (hx : Logistic.ray a.p ‖ζ‖ x = v) (χ t) :
    rate a K (‖Logistic.model a.p (plateau a η) χ ζ t‖^2) (K*√η) (η^(α/2)) ≤
      scale a.p (backCost a K v) (η^(α/2)) (t-x) := by
  have h₀ := at_plateau ha he.1 hr.cap hv hx χ t
  obtain ⟨he',h₁,h₂,_⟩ := hierarchy he hr.before.exponent
  let Y := η^(α/2) + fall a.p (t-x)
  have h₃ : η^(α/2) ≤ Y := le_add_of_nonneg_right (fall_pos ..).le
  have hf : fall a.p (t-x) ≤ Y := le_add_of_nonneg_left (Real.rpow_nonneg he.1.le _)
  have h₄ := h₁.trans (h₂.trans h₃)
  have h₅ := h₀.trans (add_le_add (mul_le_mul_of_nonneg_left (he'.trans h₄) ha.B_pos.le)
    (mul_le_mul_of_nonneg_left hf (by positivity)))
  rw [← add_mul] at h₅
  have h₆ := add_le_add (mul_le_mul_of_nonneg_left h₅ (by norm_num : (0:ℝ) ≤ 5))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₄ hk) (by norm_num : (0:ℝ) ≤ 2))
  have h₇ := add_le_add (mul_le_mul_of_nonneg_left h₆
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (cond_pos ha).le))
    (mul_le_mul_of_nonneg_left h₃ (factor_nn ha hk))
  apply h₇.trans_eq
  unfold Y scale backCost
  ring

end Spin
end DelayedHopf
