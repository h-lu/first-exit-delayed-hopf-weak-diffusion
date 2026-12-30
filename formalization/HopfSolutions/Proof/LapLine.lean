module

public import HopfSolutions.Proof.LapDecay

/-! Absolutely integrable boundary data on each open vertical line. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Bromwich

open Emission

variable {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [NormedAddCommGroup G] [NormedSpace ℂ G]
variable [NormedAddCommGroup H] [NormedSpace ℂ H]
variable {a : Data} {b : Setup} {Y : Inner} {k x y t r s u v α γ δ ε B C K D M L : ℝ}
variable {z w c h : ℂ} {n : ℤ} {F : ℂ → E} {f : ℝ → E} {A : ℂ → Modes} {P Q : Spectrum}

structure Admissible (k B : ℝ) (F : ℂ → E) : Prop where
  edge : 0 < k
  bound : 0 ≤ B
  hol : ∀ z : ℂ, k < z.re → DifferentiableAt ℂ F z
  decay : ∀ z : ℂ, k < z.re → ‖F z‖ ≤ B/‖z‖^(11/8:ℝ)

def onLine (F : ℂ → E) (γ v : ℝ) := F (vertical γ v)
def rotate (F : ℂ → E) (γ x v : ℝ) :=
  Complex.exp (Complex.I*v*x) • F (vertical γ v)

def liftExp (F : ℂ → E) (x : ℝ) (z : ℂ) := Complex.exp (z*x) • F z

def inverse (F : ℂ → E) (γ x : ℝ) :=
  ((2*π:ℝ)⁻¹) • ∫ v, liftExp F x (vertical γ v)

lemma vert_cont (γ : ℝ) : Continuous (vertical γ) := by unfold vertical; fun_prop

lemma lift_eq (F : ℂ → E) (γ x v : ℝ) :
    liftExp F x (vertical γ v) = Real.exp (γ*x) • rotate F γ x v := by
  rw [liftExp,rotate,← Complex.coe_smul,smul_smul,Complex.ofReal_exp,Complex.ofReal_mul,
    ← Complex.exp_add]
  simp only [vertical,add_mul]

lemma rotate_norm (F : ℂ → E) (γ x v : ℝ) : ‖rotate F γ x v‖ = ‖F (vertical γ v)‖ := by
  simp [rotate,norm_smul,Complex.norm_exp]

lemma inverse_eq (F : ℂ → E) (γ x : ℝ) :
    inverse F γ x = (Real.exp (γ*x)/(2*π)) • ∫ v, rotate F γ x v := by
  simp_rw [inverse,lift_eq]
  rw [integral_smul,smul_smul,← div_eq_inv_mul]

namespace Admissible
variable (hF : Admissible k B F)
include hF

lemma regular (hg : k < γ) : Continuous (onLine F γ) :=
  continuous_iff_continuousAt.mpr fun v => (hF.hol _ (hg.trans_eq (vert_re γ v).symm)).continuousAt.comp (vert_cont γ).continuousAt

lemma norm_le (hg : k < γ) (v : ℝ) : ‖F (vertical γ v)‖ ≤ lineBound B γ v :=
  (hF.decay _ (hg.trans_eq (vert_re γ v).symm)).trans
    (line_majorant (hF.edge.trans hg) hF.bound _)

lemma integrable (hg : k < γ) : Integrable (onLine F γ) :=
  (lineBound_int (hF.edge.trans hg) B).mono' (hF.regular hg).aestronglyMeasurable
    (Eventually.of_forall (hF.norm_le hg))

lemma rotate_int (hg : k < γ) (x : ℝ) : Integrable (rotate F γ x) := by
  have hc : Continuous (rotate F γ x) :=
    (show Continuous (fun v : ℝ => Complex.exp (Complex.I*v*x)) by fun_prop).smul
      (hF.regular hg)
  exact (hF.integrable hg).norm.mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun _ => (rotate_norm ..).le)

lemma lift_int (hg : k < γ) (x : ℝ) : Integrable (fun v => liftExp F x (vertical γ v)) := by
  simp_rw [lift_eq]
  exact (hF.rotate_int hg x).smul _

end Admissible

end Bromwich
end DelayedHopf
