module

public import HopfSolutions.Proof.StabilityProduction

/-! Abstract weight conditions and the price of differentiating the cutoff. -/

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

structure Weight (η b j q : ℝ) : Prop where
  size : b ∈ Icc 0 1
  loss : q ∈ Icc 0 1
  slope : |j| ≤ (√η+q)*b+η^16

lemma three_squares (x y z : ℝ) :
    (x+y+z)^2 ≤ 3*(x^2+y^2+z^2) := by
  linarith only [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (z-x)]

lemma Weight.slope_sq (p : Weight η b j q) (he : 0 < η) :
    j^2 ≤ 3*((η+q)*b^2+η^32) := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) p.slope 2
  rw [sq_abs,add_mul] at hh
  refine hh.trans ((three_squares ..).trans ?_)
  rw [mul_pow,Real.sq_sqrt he.le,mul_pow,← pow_mul,add_mul η,show 16*2=32 by rfl]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (show q^2 ≤ q from by rw [sq]; exact mul_le_of_le_one_right p.loss.1 p.loss.2) (sq_nonneg b))) le_rfl) (by norm_num)

def slopeCost (a : Data) := 3*(4*‖(diffusion a)‖)^2/(a.R/2)

lemma slope_nn (ha : a.Valid) : 0 ≤ slopeCost a :=
  div_nonneg (by positivity) (half_pos ha.R_pos).le

lemma Point.slope_sq (p : (Point a η χ M s V V' w h e)) (hw : Weight η b j q) :
    j^2*(‖coord χ V w‖)^2 ≤ 3*((η+q)*(b^2*(‖coord χ V w‖)^2)+4*M^4*η^32) := by
  apply (mul_le_mul_of_nonneg_right (hw.slope_sq p.small.1) (sq_nonneg _)).trans
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) p.bounded 2)
    (by positivity : 0 ≤ η^32)]

end Stability
end DelayedHopf
