module

public import HopfSolutions.Proof.StabilityFrontDerivative

/-! Geometric compatibility of the backward comparison cone with the shrinking interval. -/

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

def region (η c t : ℝ) := η/4-c*(η^2)*t

lemma front_split (he : 0 < η) (c T t z) :
    |z| ≤ c*(η^2)*(T-t) ∨ 1/2 ≤ (leak η c T t z) := by
  have h₁ := side_pos η c T t z
  have h₂ := side_pos η c T t (-z)
  have hs : ∀ x : ℝ, c*(η^2)*(T-t) < x → 1 ≤ side η c T t x := by
    intro x hx
    rw [side,Real.one_le_exp_iff,sub_nonneg,le_div_iff₀ (sq_pos_of_pos he)]
    linarith only [hx]
  apply or_iff_not_imp_left.mpr
  intro hz
  have hh : 1 ≤ (side η c T t z)+(side η c T t (-z)) := by
    rcases lt_abs.mp (lt_of_not_ge hz) with h|h
    · exact (hs _ h).trans (le_add_of_nonneg_right h₂.le)
    exact (hs (-z) (by linarith only [h])).trans (le_add_of_nonneg_left h₁.le)
  unfold leak front
  have hp := inv_anti₀ zero_lt_two (show 2 ≤ 1+(side η c T t z)+(side η c T t (-z)) by linarith only [hh])
  linarith only [hp]

lemma region_split (he : 0 < η) (hy : |y-x| ≤ region η c T) (t z) :
    |y+z-x| ≤ region η c t ∨ 1/2 ≤ (leak η c T t z) := by
  rcases front_split he c T t z with hz|hz
  · left
    rw [show y+z-x=y-x+z by ring]
    exact (abs_add_le ..).trans ((add_le_add hy hz).trans_eq (by unfold region; ring))
  exact Or.inr hz

lemma region_le (hc : 0 ≤ c) (ht : 0 ≤ t) : region η c t ≤ η/4 :=
  sub_le_self _ (by positivity)

lemma frontD_cont (η c T t) : Continuous (frontD η c T t) := by
  have hf := (front_smooth η c T t).continuous
  unfold frontD side
  fun_prop

end Stability
end DelayedHopf
