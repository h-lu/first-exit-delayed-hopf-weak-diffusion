module

public import HopfSolutions.Proof.StabilityCross

/-! The local weighted production inequality with constants independent of the time horizon. -/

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

lemma transport_pos (ha : a.Valid) (M) : 0 < transportCost a M := by
  have := slope_nn ha
  unfold transportCost
  positivity

lemma growth_pos (ha : a.Valid) (hM : 0 < M) : 0 < growthCost a M := by
  have := slope_nn ha
  have := ha.R_pos
  unfold growthCost reactionRate gradientCost
  positivity

lemma tail_nn (ha : a.Valid) (M) : 0 ≤ tailCost a M := by
  have := slope_nn ha
  unfold tailCost
  positivity

def netWork (a : Data) (χ M s b j q : ℝ) (V V' w h g e : ℂ) :=
  b^2*(workAt χ s V V' w e-transportCost a M*q*(‖coord χ V w‖)^2-production a χ V w h g)-
    2*b*j*current a χ V w g

lemma Point.balance (p : (Point a η χ M s V V' w h e)) (hw : Weight η b j q) (hz : ‖w‖ ≤ M*√η ∨ 1/2 ≤ q) (g : ℂ) :
    netWork a χ M s b j q V V' w h g e ≤
      growthCost a M*η*(b^2*(‖coord χ V w‖)^2)+tailCost a M*η^31 := by
  have he := p.small.1
  have hq := hw.loss.1
  have h₀ := slope_nn p.valid
  have h₁ := mul_le_mul_of_nonneg_left p.reaction_work (sq_nonneg b)
  have h₂ := mul_le_mul_of_nonneg_left (p.absorb g) (sq_nonneg b)
  have h₃ := p.cross hw g
  have h₄ := mul_le_mul_of_nonneg_right (p.zone hw hz) (by positivity : 0 ≤ b^2*(‖coord χ V w‖)^2)
  have h₅ := mul_le_mul_of_nonneg_right (pow_le_one₀ hw.size.1 hw.size.2 (n := 2))
    (by positivity : 0 ≤ M^4*η^31)
  have h₆ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one he.le p.small.2
    (by decide : 31 ≤ 32)) (by positivity : 0 ≤ slopeCost a*M^4)
  unfold netWork transportCost growthCost tailCost
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,show 0 ≤ q*b^2*(‖coord χ V w‖)^2 by positivity]

end Stability
end DelayedHopf
