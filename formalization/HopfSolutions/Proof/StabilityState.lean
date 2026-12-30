module

public import HopfSolutions.Proof.StabilityFlux

/-! Time differentiation of the moving weighted difference. -/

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

def state (η χ c T : ℝ) (Y F : ℝ → ℝ → ℂ) (t z : ℝ) :=
  (front η c T t z) • coord χ (Y t z) (F t z)

def stateRate (η χ c T : ℝ) (Y Y' F F' : ℝ → ℝ → ℂ) (t z : ℝ) :=
  (-c*(leak η c T t z)*(front η c T t z)) • coord χ (Y t z) (F t z) +
    (front η c T t z) • (coord χ (Y' t z) (F t z)+coord χ (Y t z) (F' t z))

lemma state_time (hY : HasDerivAt (fun t => Y t z) (Y' t z) t)
    (hF : HasDerivAt (fun t => F t z) (F' t z) t) (η χ c T) :
    HasDerivAt (fun t => state η χ c T Y F t z)
      (stateRate η χ c T Y Y' F F' t z) t := by
  have hh := (front_time η c T t z).smul (chart_deriv χ hY hF)
  rw [add_comm] at hh
  exact hh

lemma state_space (hY : ContDiff ℝ 2 (Y t)) (hF : ContDiff ℝ 2 (F t)) (η χ c T) :
    ContDiff ℝ 2 (state η χ c T Y F t) :=
  (front_smooth η c T t).smul (chart_smooth χ hY hF)

lemma stateRate_cont (hY : Continuous (Y t)) (hY' : Continuous (Y' t))
    (hF : Continuous (F t)) (hF' : Continuous (F' t)) (η χ c T) :
    Continuous (stateRate η χ c T Y Y' F F' t) := by
  have hf := (front_smooth η c T t).continuous
  exact (((continuous_const.mul (leak_cont ..)).mul hf).smul (chart_cont χ hY hF)).add
    (hf.smul ((chart_cont χ hY' hF).add (chart_cont χ hY hF')))


lemma smul_front (η c T t z) (w : ℂ) : ‖(front η c T t z) • w‖ ≤ ‖w‖ := by
  rw [norm_smul,Real.norm_of_nonneg (front_pos ..).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (front_le ..)

lemma coord_bound (hc : |χ| ≤ 1) (hV : ‖V‖ ≤ B) (hw : ‖w‖ ≤ M) :
    (‖coord χ V w‖) ≤ 2*B*M := by
  apply (coord_le hc V w).trans
  exact mul_le_mul (mul_le_mul_of_nonneg_left hV zero_le_two) hw (norm_nonneg _)
    (mul_nonneg zero_le_two ((norm_nonneg _).trans hV))

lemma state_le (hc : |χ| ≤ 1) (hY : ‖Y t z‖ ≤ B) (hF : ‖F t z‖ ≤ M) (η c T) :
    ‖state η χ c T Y F t z‖ ≤ 2*B*M :=
  (smul_front ..).trans (coord_bound hc hY hF)

lemma stateRate_le (hc : |χ| ≤ 1) (hY : ‖Y t z‖ ≤ B) (hY' : ‖Y' t z‖ ≤ A)
    (hF : ‖F t z‖ ≤ M) (hF' : ‖F' t z‖ ≤ C) (η c T) :
    ‖stateRate η χ c T Y Y' F F' t z‖ ≤ |c| * (2*B*M)+(2*A*M+2*B*C) := by
  unfold stateRate
  apply (norm_add_le ..).trans
  refine add_le_add ?_ ((smul_front ..).trans ((norm_add_le ..).trans
    (add_le_add (coord_bound hc hY' hF) (coord_bound hc hY hF'))))
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_mul,abs_neg,abs_of_pos (front_pos ..),
    abs_of_nonneg (leak_range ..).1]
  exact mul_le_mul ((mul_le_of_le_one_right (mul_nonneg (abs_nonneg _)
    (leak_range ..).1) (front_le ..)).trans
    (mul_le_of_le_one_right (abs_nonneg _) (leak_range ..).2))
    (coord_bound hc hY hF) (norm_nonneg _) (abs_nonneg _)

end Stability
end DelayedHopf
