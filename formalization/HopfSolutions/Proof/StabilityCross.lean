module

public import HopfSolutions.Proof.StabilityWeight

/-! Paying for the two spatial weights with the remaining elliptic dissipation. -/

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

lemma Point.cross (p : (Point a η χ M s V V' w h e)) (hw : Weight η b j q) (g : ℂ) :
    -(2*b*j*current a χ V w g) ≤
      a.R/4*(b^2*(‖conj V*g‖)^2)+slopeCost a*((η+q)*(b^2*(‖coord χ V w‖)^2)+4*M^4*η^32) := by
  have hr := half_pos p.valid.R_pos
  have hb := hw.size.1
  apply (neg_le_abs _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*b)]
  apply (mul_le_mul_of_nonneg_left (current_le p.phase_le a V w g) (by positivity)).trans
  apply le_trans (b := (4*‖(diffusion a)‖*(|j| * (‖coord χ V w‖)))*(b*(‖conj V*g‖))) (le_of_eq (by ring))
  apply (young hr _ _).trans
  rw [mul_pow b,mul_pow,mul_pow |j|,sq_abs,slopeCost]
  apply add_le_add (le_of_eq (by ring))
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (p.slope_sq hw)
    (sq_nonneg (4*‖(diffusion a)‖))) hr.le).trans_eq
  ring

def transportCost (a : Data) (M : ℝ) := 1+328*M^2+slopeCost a
def growthCost (a : Data) (M : ℝ) :=
  reactionRate M+gradientCost a M+164*M^2+slopeCost a
def tailCost (a : Data) (M : ℝ) := (1+4*slopeCost a)*M^4

lemma Point.zone (p : (Point a η χ M s V V' w h e)) (hw : Weight η b j q) (hz : ‖w‖ ≤ M*√η ∨ 1/2 ≤ q) :
    ‖w‖^2 ≤ M^2*(η+2*q) := by
  rw [mul_add]
  rcases hz with h|h
  · have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [mul_pow,Real.sq_sqrt p.small.1.le] at hh
    exact hh.trans (le_add_of_nonneg_right (by have := hw.loss.1; positivity))
  apply (pow_le_pow_left₀ (norm_nonneg _) p.error 2).trans
  have := p.small.1
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg M),mul_nonneg (sq_nonneg M) this.le]

end Stability
end DelayedHopf
