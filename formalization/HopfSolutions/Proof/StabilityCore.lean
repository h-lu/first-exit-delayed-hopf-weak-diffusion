module

public import HopfSolutions.Proof.StabilityExponential

/-! A smaller real interval on which the endpoint trace has a fixed positive weight. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Stability

open DampingEnergy LocalPDE Persist Picard
variable {a : Data} {η χ s t r R x y z v δ ε A B C D H K M P c q b m j T : ℝ}
variable {u : Trajectory} {X : Space}
variable {w w' V V' g h e k Z W ξ ζ ω β : ℂ}
variable {U U' Y Y' F F' G G' : ℝ → ℝ → ℂ} {f g₀ h₀ : ℝ → ℂ}

def core (η : ℝ) := 3*η^2

lemma core_pos (he : 0 < η) : 0 < core η := by unfold core; positivity

lemma core_decay (he : 0 < η) : decay (η^2) (core η) ≤ 1/2 := by
  apply (decay_exp ..).trans
  rw [neg_div,core,mul_div_cancel_right₀ _ (sq_pos_of_pos he).ne',Real.exp_neg,
    ← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith only [Real.add_one_le_exp (3:ℝ)]

lemma core_small : ∀ᶠ η in 𝓝[>] (0:ℝ), core η ≤ (Picard.reach η) ∧ core η ≤ period := by
  filter_upwards [eta_small,
    (Logistic.scale_mul (by norm_num : (0:ℝ) < 11/16) 12).eventually_le_const zero_lt_one,
    (show Tendsto core (𝓝[>] (0:ℝ)) (𝓝 0) by
      simpa using! (eta_tendsto.pow 2).const_mul 3).eventually_le_const period_pos]
    with η he hh hp
  refine ⟨?_,hp⟩
  have hs := mul_le_mul_of_nonneg_right hh (Persist.radius_pos he.1).le
  rw [mul_assoc,one_mul,Persist.radius,← Real.rpow_add he.1,
    show (11/16:ℝ)+21/16=(2:ℕ) by norm_num,Real.rpow_natCast] at hs
  unfold core Picard.reach Persist.radius
  linarith only [hs]

def minimum := (Real.cosh 3)⁻¹/2
def insideMin := (1+2*Real.exp 3)⁻¹

lemma minimum_pos : 0 < minimum := half_pos (inv_pos.mpr (Real.cosh_pos _))
lemma insideMin_pos : 0 < insideMin := by unfold insideMin; positivity

end Stability
end DelayedHopf
