module

public import HopfSolutions.Proof.StabilityDamping

/-! The reaction in coordinates based at the approximate solution. -/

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

def difference (χ s : ℝ) (V w : ℂ) :=
  ((s:ℂ)-Complex.I)*w-beta χ*(((‖V+w‖^2:ℝ):ℂ)*(V+w)-((‖V‖^2:ℝ):ℂ)*V)

def drift (χ P s : ℝ) (V : ℂ) :=
  ((s:ℂ)-P)+beta χ*((P:ℂ)-(‖V‖^2:ℝ))

def linear (χ P s : ℝ) (V V' w e : ℂ) :=
  drift χ P s V*(conj V*w)+conj (V'-Picard.speed χ P*V)*w-conj V*e

lemma speed_conj (χ P : ℝ) : conj (Picard.speed χ P) = -Picard.speed χ P := by
  simp [Picard.speed]

lemma reaction_id (χ P s : ℝ) (V V' w e : ℂ) :
    conj V'*w+conj V*(difference χ s V w-e) =
      linear χ P s V V' w e-nonlinear χ V w (excess V w) := by
  have h : ((‖V‖^2:ℝ):ℂ) = conj V*V := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [linear,drift,nonlinear,excess,difference,map_sub,map_mul,speed_conj,Picard.speed_law,
    Complex.ofReal_sub,h]
  ring

lemma drift_le (hc : |χ| ≤ 1) (hs : |s-P| ≤ M*η)
    (hV : |‖V‖^2-P| ≤ M*η) : ‖drift χ P s V‖ ≤ 3*M*η := by
  unfold drift
  apply (norm_add_le ..).trans
  rw [norm_mul,← Complex.ofReal_sub,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_real,Real.norm_eq_abs,abs_sub_comm P]
  exact (add_le_add hs (mul_le_mul (Picard.beta_le hc) hV (abs_nonneg _) zero_le_two)).trans_eq
    (by ring)

end Stability
end DelayedHopf
