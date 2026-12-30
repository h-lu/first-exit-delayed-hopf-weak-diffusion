module

public import HopfSolutions.Proof.StabilityCoercive

/-! Calculus rules for the real-linear coordinate change. -/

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

def change (χ : ℝ) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.id ℝ ℂ -
    (ContinuousLinearMap.toSpanSingleton ℝ (Complex.I*(χ:ℂ))).comp Complex.reCLM

lemma change_apply (χ : ℝ) (z : ℂ) : change χ z = shear χ z := by
  simp [change,shear,Complex.real_smul,mul_comm]

lemma shear_cont (χ : ℝ) : Continuous (shear χ) :=
  (change χ).continuous.congr (fun z => change_apply χ z)

lemma shear_smooth (χ : ℝ) : ContDiff ℝ 2 (shear χ) := by
  rw [← show change χ = shear χ from funext (change_apply χ)]
  exact (change χ).contDiff

lemma shear_deriv (χ : ℝ) (hf : HasDerivAt f w x) :
    HasDerivAt (fun s => shear χ (f s)) (shear χ w) x := by
  have h := (change χ).hasFDerivAt.comp_hasDerivAt x hf
  simpa only [Function.comp_def,change_apply] using h

lemma conjugate (hf : HasDerivAt f w x) : HasDerivAt (fun s => conj (f s)) (conj w) x :=
  Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hf

lemma dot_sub (w z k : ℂ) : dot w (z-k) = dot w z-dot w k := inner_sub_right ..

lemma dot_add (w z k : ℂ) : dot w (z+k) = dot w z+dot w k := inner_add_right ..

lemma dot_real (w z : ℂ) (r : ℝ) : dot w ((r:ℂ)*z) = r*dot w z :=
  real_inner_smul_right ..

lemma dot_le (w z : ℂ) : dot w z ≤ ‖w‖*‖z‖ := real_inner_le_norm ..

end Stability
end DelayedHopf
