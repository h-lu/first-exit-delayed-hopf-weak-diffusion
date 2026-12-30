module

public import HopfSolutions.Proof.StabilitySpatial

/-! Absorbing the phase-gradient terms in one half of the elliptic dissipation. -/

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

lemma principal (ha : a.Valid) (hc : |χ| ≤ Spin.angle a) (V g) :
    a.R/2*(‖conj V*g‖)^2 ≤ dot (coord χ V g) (coord χ V ((diffusion a)*g)) := by
  rw [coord,coord,show conj V*((diffusion a)*g) = (diffusion a)*(conj V*g) by ring]
  exact elliptic ha hc _

lemma minus (w z : ℂ) : -dot w z ≤ ‖w‖*‖z‖ :=
  (neg_le_abs _).trans (abs_real_inner_le_norm ..)

lemma Point.production_le (p : (Point a η χ M s V V' w h e)) (g : ℂ) :
    a.R/2*(‖conj V*g‖)^2-production a χ V w h g ≤ 10*M^2*‖(diffusion a)‖*√η*(‖coord χ V w‖)*(‖conj V*g‖) := by
  have h₁ := (minus _ _).trans (mul_le_mul p.ref_grad (diff_coord p.phase_le a V g)
    (norm_nonneg _) (by positivity))
  have h₂ := (minus (coord χ V w) _).trans (mul_le_mul_of_nonneg_left (p.ref_flux g) (norm_nonneg _))
  rw [production,dot,inner_add_left]
  unfold dot at h₁ h₂
  have hh := principal p.valid p.phase V g
  unfold dot at hh
  linarith only [hh,h₁,h₂]

def gradientCost (a : Data) (M : ℝ) := (10*M^2*‖(diffusion a)‖)^2/(a.R/2)

lemma Point.absorb (p : (Point a η χ M s V V' w h e)) (g : ℂ) :
    a.R/4*(‖conj V*g‖)^2-production a χ V w h g ≤ gradientCost a M*η*(‖coord χ V w‖)^2 := by
  have hh := young (half_pos p.valid.R_pos) (10*M^2*‖(diffusion a)‖*√η*(‖coord χ V w‖)) (‖conj V*g‖)
  rw [mul_pow,mul_pow _ (√η),Real.sq_sqrt p.small.1.le] at hh
  unfold gradientCost
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh,p.production_le g]

end Stability
end DelayedHopf
