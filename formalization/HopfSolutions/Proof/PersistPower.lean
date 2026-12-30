module

public import HopfSolutions.Proof.PersistLate

/-! Suppression of all nonzero modes and the radial error after a fixed logarithmic delay. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Persist

open Logistic
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X Y : Space} {u : Trajectory} {d m n : ℕ} {V : Variations} {J : Covers}
variable {P h ε δ C H h₀ h₁ g₀ C₀ C₁ C₅ K₀ K₁ M₀ M₁ D₀ ρ₀ : ℝ}
variable {U : ℝ → Jet} {S : Finset ℤ} {ζ ξ : ℂ} {f g : ℂ → ℂ}

lemma suppressed (ha : a.Valid) (he : 0 < η) (hl : 1 ≤ L η) (ht : (20/a.p)*L η ≤ t) :
    Real.exp (-(3*a.p/2)*t) ≤ η^20 ∧ Spin.fall a.p t ≤ η^20 := by
  have h := (mul_le_mul_of_nonneg_left ht ha.p_pos.le)
  rw [← mul_assoc,mul_div_cancel₀ _ ha.p_pos.ne'] at h
  have hη : η^20 = Real.exp (-20*L η) := by
    rw [L_eq,neg_mul_neg,show (20:ℝ) = (20:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log he]
  rw [hη,Spin.fall,Real.exp_le_exp,Real.exp_le_exp]
  constructor <;> linarith only [h,hl]

lemma deep (he : η ∈ Ioc 0 1) : η^20 ≤ (η^(3/2:ℝ)) := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge he.1 he.2 (by norm_num)

lemma modes (g : (Spin.Stage a b η χ u X V K M v (1/4) x T (Fast.selected a b η χ u X) (Fast.solution a b η χ u X) S U)) (hl : 1 ≤ L η) (ht : (20/a.p)*L η ≤ T-x) :
    Band.high S (smallDegree η) (Fast.width η) (U T) ≤ (Spin.cond a*Spin.boundCost a K M v)*η^20 := by
  have h := g.input
  apply (g.modes ⟨g.start.2,le_rfl⟩).trans
  exact mul_le_mul (mul_le_of_le_one_right g.positive.le (Real.sqrt_le_one.mpr h.small.2))
    (suppressed h.valid h.small.1 hl ht).1 (Real.exp_pos _).le g.positive.le


lemma power (g : (Spin.Stage a b η χ u X V K M v (1/4) x T (Fast.selected a b η χ u X) (Fast.solution a b η χ u X) S U)) (hl : 1 ≤ L η) (ht : (20/a.p)*L η ≤ T-x) :
    |‖Spin.center (U T)‖^2-(plateau a η)| ≤ (2*(Spin.powerPrice a K M v)+4*(v⁻¹)^2)*(η^(3/2:ℝ)) := by
  have h := g.input
  have he := h.small.1
  have hη : η*√η = (η^(3/2:ℝ)) := by
    rw [mul_comm,Real.sqrt_eq_rpow,← Real.rpow_add_one he.ne']; norm_num
  have hf := (suppressed h.valid he hl ht).2.trans (deep h.small)
  have h₀ := g.accurate (t := T) ⟨g.start.2,le_rfl⟩
  rw [hη] at h₀
  have h₁ := Spin.gap_estimate (h.valid.plateau_pos he) g.small.cap g.level g.cross χ T
  apply (abs_sub_le _ (‖(Logistic.model a.p (plateau a η) χ (Amplify.origin a b η χ u X)) T‖^2) _).trans
  rw [abs_sub_comm (‖(Logistic.model a.p (plateau a η) χ (Amplify.origin a b η χ u X)) T‖^2)]
  apply (add_le_add h₀ h₁).trans
  rw [add_mul,show 2*(Spin.powerPrice a K M v)*(η^(3/2:ℝ)) = (Spin.powerPrice a K M v)*((η^(3/2:ℝ))+(η^(3/2:ℝ))) by ring]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add
    ((mul_le_of_le_one_left (Spin.fall_pos ..).le
      (Real.rpow_le_one he.le h.small.2 (by norm_num : (0:ℝ) ≤ 1/4))).trans hf)
    le_rfl) g.powerPrice_nn) (mul_le_mul_of_nonneg_left hf (by positivity))

end Persist
end DelayedHopf
