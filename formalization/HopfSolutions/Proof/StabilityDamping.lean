module

public import HopfSolutions.Proof.StabilityCubic

/-! A one-sided reaction estimate in the moving phase coordinates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Stability

open DampingEnergy LocalPDE Persist Picard
variable {a : Data} {η χ s t r R x y z v δ ε A B C D H K M P c p q b m j T : ℝ}
variable {u : Trajectory} {X : Space}
variable {w w' V V' g h e k Z W ξ ζ ω β : ℂ}
variable {U U' Y Y' F F' G G' : ℝ → ℝ → ℂ} {f g₀ h₀ : ℝ → ℂ}

def excess (V w : ℂ) := ‖V+w‖^2-‖V‖^2

lemma excess_eq (V w : ℂ) : excess V w = 2*(conj V*w).re + ‖w‖^2 := by
  rw [excess,norm_add_sq_real,Complex.inner,mul_comm (conj V)]
  ring

lemma nonlinear_le (hc : |χ| ≤ 1) (V w : ℂ) :
    -dot (coord χ V w) (shear χ (nonlinear χ V w (excess V w))) ≤
      164*‖w‖^2*‖coord χ V w‖^2 := by
  rw [nonlinear_eq]
  have hh := beta_dot hc (conj V*w)
  rw [norm_mul,Complex.norm_conj] at hh
  apply (quartic ‖V‖ ‖w‖ _ _ _ (excess_eq V w) hh).trans
  have ht := shear_lower hc (conj V*w)
  rw [norm_mul,Complex.norm_conj] at ht
  unfold coord
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht 2)
    (by positivity : 0 ≤ 41*‖w‖^2)).trans_eq (by ring)

lemma coord_le (hc : |χ| ≤ 1) (V w) :
    ‖coord χ V w‖ ≤ 2*‖V‖*‖w‖ := by
  simpa only [coord,norm_mul,Complex.norm_conj,mul_assoc] using shear_le hc (conj V*w)

lemma coord_lower (hc : |χ| ≤ 1) (hV : 1 ≤ M*‖V‖) (w) :
    ‖w‖ ≤ 2*M*‖coord χ V w‖ := by
  have hM : 0 < M := pos_of_mul_pos_left (zero_lt_one.trans_le hV) (norm_nonneg _)
  have hh := shear_lower hc (conj V*w)
  rw [norm_mul,Complex.norm_conj] at hh
  unfold coord
  linarith only [mul_le_mul_of_nonneg_left hh hM.le,mul_le_mul_of_nonneg_right hV (norm_nonneg w)]

end Stability
end DelayedHopf
