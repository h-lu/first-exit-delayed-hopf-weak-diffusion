module

public import HopfSolutions.Proof.StabilityProduct

/-! The moving coordinate as a bilinear map of the profile and the difference. -/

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

def chart (χ : ℝ) (V w : ℝ → ℂ) (x : ℝ) := coord χ (V x) (w x)

lemma chart_cont (χ) (hf : Continuous f) (hg : Continuous g₀) :
    Continuous (chart χ f g₀) :=
  (shear_cont χ).comp (hf.star.mul hg)

lemma chart_smooth (χ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g₀) :
    ContDiff ℝ 2 (chart χ f g₀) :=
  (shear_smooth χ).comp ((Complex.conjCLE.contDiff.comp hf).mul hg)

lemma chart_deriv (χ) (hf : HasDerivAt f V' x) (hg : HasDerivAt g₀ w' x) :
    HasDerivAt (chart χ f g₀) (coord χ V' (g₀ x)+coord χ (f x) w') x := by
  have hh := shear_deriv χ ((conjugate hf).mul hg)
  rw [shear_add] at hh
  exact hh

lemma coord_left (χ r : ℝ) (V w : ℂ) : coord χ (r • V) w = r • coord χ V w := by
  rw [coord,coord,Complex.real_smul,map_mul,Complex.conj_ofReal,mul_assoc,shear_real,
    Complex.real_smul]

lemma coord_right (χ r : ℝ) (V w : ℂ) : coord χ V (r • w) = r • coord χ V w := by
  rw [coord,coord,Complex.real_smul,mul_left_comm,shear_real,Complex.real_smul]

lemma chart_scaled (χ) (hf : HasDerivAt f (δ • V') x) (hg : HasDerivAt g₀ (δ • w') x) :
    HasDerivAt (chart χ f g₀)
      (δ • (coord χ V' (g₀ x)+coord χ (f x) w')) x := by
  rw [smul_add,← coord_left,← coord_right]
  exact chart_deriv χ hf hg

end Stability
end DelayedHopf
