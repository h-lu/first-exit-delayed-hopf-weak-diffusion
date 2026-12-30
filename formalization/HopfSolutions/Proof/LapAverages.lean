module

public import HopfSolutions.Proof.LapRead
public import HopfSolutions.Proof.ArcIntegral

/-! Continuity of the two probability averages before restriction to the unit interval. -/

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
variable {z w c : ℂ} {n : ℤ} {F : ℂ → E} {f : ℝ → E} {A : ℂ → Modes} {P Q : Spectrum}

open Arc
variable {R : Spectrum}

lemma average2_cont (hp : Continuous P) (hq : Continuous Q) :
    Continuous (average2 P Q) := by
  have hh : Continuous (Function.uncurry (pair P Q)) := by
    unfold Function.uncurry pair
    exact (Arc.mul.continuous.comp (hp.comp (by fun_prop))).clm_apply (hq.comp (by fun_prop))
  have ht := continuous_parametric_integral_of_continuous (μ := arcMeasure)
    hh (isCompact_Icc (a := (0:ℝ)) (b := 1))
  rw [Measure.restrict_eq_self_of_ae_mem arc_mem] at ht
  exact ht

lemma average3_cont (hp : Continuous P) (hq : Continuous Q) (hr : Continuous R) :
    Continuous (average3 P Q R) := by
  have hh : Continuous (Function.uncurry (tri P Q R)) := by
    unfold Function.uncurry Arc.tri Arc.part
    exact (Arc.mul.continuous.comp ((Arc.mul.continuous.comp
      (hp.comp (by fun_prop))).clm_apply (hq.comp (by fun_prop)))).clm_apply (hr.comp (by fun_prop))
  have ht := continuous_parametric_integral_of_continuous (μ := dir)
    hh triangle_compact
  rw [Measure.restrict_eq_self_of_ae_mem dir_mem] at ht
  exact ht

lemma positive_basis (hx : 0 ≤ x) : basis x = (rootK x:ℂ)⁻¹ := by
  rcases hx.eq_or_lt with hx|hx
  · subst x
    simp [basis,kernel_neg _ (le_refl 0),rootK]
  exact basis_exact hx

lemma raw_eq (P : Spectrum) (hx : 0 ≤ x) :
    rawOdd P x = (rootK x)⁻¹ • P x := by
  rw [rawOdd,positive_basis hx,← Complex.ofReal_inv,Complex.coe_smul]
  rfl

lemma rescale (hx : 0 < x) (r : ℝ) (f : ℝ → E) :
    (∫ t in (0:ℝ)..r*x, f t) = ∫ t in (0:ℝ)..r, x • f (t*x) := by
  rw [intervalIntegral.integral_smul,intervalIntegral.integral_comp_mul_right _ hx.ne',
    zero_mul,smul_inv_smul₀ hx.ne']

end Bromwich
end DelayedHopf
