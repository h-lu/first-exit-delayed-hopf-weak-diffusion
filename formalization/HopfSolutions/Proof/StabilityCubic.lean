module

public import HopfSolutions.Proof.StabilityLinear

/-! The radial damping absorbs the mixed cubic terms, leaving a quartic error. -/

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

def coord (χ : ℝ) (V w : ℂ) := shear χ (conj V*w)

def nonlinear (χ : ℝ) (V w : ℂ) (ρ : ℝ) :=
  (ρ:ℂ)*beta χ*(((‖V‖^2:ℝ):ℂ)+conj V*w)

lemma beta_dot (hc : |χ| ≤ 1) (z : ℂ) :
    |dot (shear χ z) (shear χ (beta χ*z))| ≤ 8*‖z‖^2 := by
  have hh := (abs_real_inner_le_norm ..).trans
    (mul_le_mul (shear_le hc z) (shear_le hc (beta χ*z)) (norm_nonneg _) (by positivity))
  rw [norm_mul] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right (Picard.beta_le hc) (sq_nonneg ‖z‖)]

lemma nonlinear_eq (χ : ℝ) (V w : ℂ) (ρ : ℝ) :
    dot (coord χ V w) (shear χ (nonlinear χ V w ρ)) =
      ρ*(‖V‖^2*(conj V*w).re+dot (coord χ V w) (shear χ (beta χ*(conj V*w)))) := by
  rw [nonlinear,mul_assoc (ρ:ℂ),shear_real,dot_real,mul_add,mul_comm (beta χ) ((‖V‖^2:ℝ):ℂ),
    shear_add,shear_real,shear_beta,dot_add,dot_real,coord,shear_one]

lemma quartic (v w ρ d R : ℝ) (h : ρ = 2*d+w^2) (hb : |R| ≤ 8*(v*w)^2) :
    -(ρ*(v^2*d+R)) ≤ 41*w^2*(v*w)^2 := by
  have hh := mul_le_mul_of_nonneg_left hb (abs_nonneg ρ)
  have h₁ := (neg_le_abs (ρ*R)).trans (by rw [abs_mul])
  have he := sq_nonneg (v*|ρ| - 9*w*(v*w))
  rw [sub_sq,mul_pow v |ρ|,sq_abs] at he
  have hh' := congrArg (fun x => ρ*v^2*x) h
  linarith only [hh,h₁,he,hh',mul_le_mul_of_nonneg_right (le_abs_self ρ) (sq_nonneg (v*w)),
    mul_nonneg (abs_nonneg ρ) (sq_nonneg (v*w)),mul_nonneg (sq_nonneg w) (sq_nonneg (v*w))]

end Stability
end DelayedHopf
