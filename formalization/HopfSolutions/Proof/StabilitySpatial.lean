module

public import HopfSolutions.Proof.StabilityWork

/-! The principal gradient energy and the commutators from the moving reference. -/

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

def current (a : Data) (χ : ℝ) (V w g : ℂ) :=
  dot (coord χ V w) (coord χ V ((diffusion a)*g))

def production (a : Data) (χ : ℝ) (V w h g : ℂ) :=
  dot (coord χ V g+coord χ h w) (coord χ V ((diffusion a)*g))+
    dot (coord χ V w) (coord χ h ((diffusion a)*g))

lemma diff_coord (hc : |χ| ≤ 1) (a : Data) (V g : ℂ) :
    ‖coord χ V ((diffusion a)*g)‖ ≤ 2*‖(diffusion a)‖*(‖conj V*g‖) := by
  rw [coord,show conj V*((diffusion a)*g) = (diffusion a)*(conj V*g) by ring]
  exact (shear_le hc _).trans_eq (by rw [norm_mul,mul_assoc])

lemma current_le (hc : |χ| ≤ 1) (a : Data) (V w g : ℂ) :
    |current a χ V w g| ≤ 2*‖(diffusion a)‖*(‖coord χ V w‖)*(‖conj V*g‖) := by
  apply (abs_real_inner_le_norm ..).trans
  exact (mul_le_mul_of_nonneg_left (diff_coord hc a V g) (norm_nonneg _)).trans_eq (by ring)

lemma Point.lower_grad (p : (Point a η χ M s V V' w h e)) (g : ℂ) : ‖g‖ ≤ M*(‖conj V*g‖) := by
  rw [norm_mul,Complex.norm_conj,← mul_assoc]
  exact le_mul_of_one_le_left (norm_nonneg _) p.inverse

lemma Point.ref_grad (p : (Point a η χ M s V V' w h e)) : ‖coord χ h w‖ ≤ 4*M^2*√η*(‖coord χ V w‖) := by
  have hm := p.pos
  apply (coord_le p.phase_le h w).trans
  exact (mul_le_mul (mul_le_mul_of_nonneg_left p.slope zero_le_two)
    p.distance (norm_nonneg _) (by positivity)).trans_eq (by ring)

lemma Point.ref_flux (p : (Point a η χ M s V V' w h e)) (g : ℂ) :
    ‖coord χ h ((diffusion a)*g)‖ ≤ 2*M^2*‖(diffusion a)‖*√η*(‖conj V*g‖) := by
  have hm := p.pos
  apply (coord_le p.phase_le h _).trans
  rw [norm_mul]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left p.slope zero_le_two)
    (mul_le_mul_of_nonneg_left (p.lower_grad g) (norm_nonneg _))
    (by positivity) (by positivity)).trans_eq (by ring)

end Stability
end DelayedHopf
