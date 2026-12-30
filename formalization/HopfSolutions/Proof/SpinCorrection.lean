module

public import HopfSolutions.Proof.SpinIntensity

/-! The plateau defect and the square of the nonzero mode estimate at late times. -/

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

def residualCost (a : Data) (v : ℝ) := a.B/a.p*(4*(v⁻¹)^2)

lemma square_modes (hp : 0 < p) (he : 0 ≤ η) (ht : 0 ≤ t)
    (hn : 0 ≤ H) (hh : H ≤ A*√η*Real.exp (-(3*p/2)*t)) :
    H^2 ≤ A^2*η*fall p t := by
  apply (pow_le_pow_left₀ hn hh 2).trans
  rw [mul_pow,mul_pow,Real.sq_sqrt he,sq (Real.exp _),← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith only [mul_nonneg hp.le ht])) (by positivity)

lemma refined_defect (ha : a.Valid) (he : 0 < η) (hp : plateau a η ≤ 2)
    (hv : 0 < v) (hx : Logistic.ray a.p ‖ζ‖ x = v) (χ t)
    (hs : |s-plateau a η| ≤ K*η^2) :
    |Logistic.defect a.p (plateau a η) s (‖Logistic.model a.p (plateau a η) χ ζ t‖^2)| ≤
      K*η^2 + residualCost a v*η*fall a.p (t-x) := by
  have hh := gap_estimate (ha.plateau_pos he) hp hv hx χ t
  have hb := ha.B_pos
  have hr := ha.p_pos
  have hr' := ha.plateau_pos he
  apply (abs_add_le ..).trans
  apply add_le_add hs
  rw [one_sub_div hr'.ne',abs_mul,abs_div,
    abs_of_pos hr',abs_of_pos (sub_pos.mpr (ha.plateau_gt he)),
    show plateau a η - a.p = a.B*η by rw [plateau,add_sub_cancel_left]]
  apply (mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right hh hr'.le).trans
    (div_le_div_of_nonneg_left (by have := fall_pos a.p (t-x); positivity)
      hr (ha.plateau_gt he).le)) (mul_nonneg hb.le he.le)).trans_eq
  unfold residualCost
  ring

end Spin
end DelayedHopf
