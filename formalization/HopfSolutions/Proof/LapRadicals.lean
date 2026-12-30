module

public import HopfSolutions.Proof.LapAverages

/-! Exact square-root factors in the arcsine and Dirichlet changes of variables. -/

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

lemma root_part (hx : 0 ≤ x) (_ht : 0 ≤ t) :
    rootK (t*x) = rootK x * Real.sqrt t := by
  rw [rootK,rootK,← Real.sqrt_mul (by positivity)]
  congr 1
  ring

lemma root_sq (x : ℝ) (hx : 0 ≤ x) : rootK x^2 = 6*π*x :=
  Real.sq_sqrt (by positivity)

lemma double_factor (hx : 0 < x) (ht : t ∈ Icc (0:ℝ) 1) :
    x * ((rootK (t*x))⁻¹ * (rootK ((1-t)*x))⁻¹) = 1/6 * Arc.edge 1 t := by
  rw [← mul_inv,root_part hx.le ht.1,root_part hx.le (sub_nonneg.mpr ht.2),
    mul_mul_mul_comm,← sq,root_sq _ hx.le,← Real.sqrt_mul ht.1,Arc.edge]
  simp only [mul_inv]
  field_simp

lemma triple_factor (hx : 0 < x) (ht : t ∈ Icc (0:ℝ) 1)
    (hu : u ∈ Icc 0 (1-t)) :
    x * (x * ((rootK (t*x))⁻¹ * ((rootK (u*x))⁻¹ * (rootK ((1-t-u)*x))⁻¹))) =
      x/(3*rootK x)*Arc.density (t,u) := by
  have hp := rootK_pos hx
  have ha : 0 ≤ 1-t-u := sub_nonneg.mpr hu.2
  rw [root_part hx.le ht.1,root_part hx.le hu.1,root_part hx.le ha,Arc.density]
  simp only [Arc.part,mul_inv,Real.sqrt_mul (mul_nonneg ht.1 hu.1),Real.sqrt_mul ht.1]
  field_simp
  rw [root_sq _ hx.le]
  ring

lemma rescale_C (hx : 0 < x) (r : ℝ) (f : ℝ → E) :
    (∫ t in (0:ℝ)..r*x, f t) = ∫ t in (0:ℝ)..r, (x:ℂ) • f (t*x) := by
  simp_rw [Complex.coe_smul]
  exact rescale hx r f

lemma rescale_unit (hx : 0 < x) (f : ℝ → E) :
    (∫ t in (0:ℝ)..x, f t) = ∫ t in (0:ℝ)..1, (x:ℂ) • f (t*x) := by
  simpa only [one_mul] using rescale_C hx 1 f

end Bromwich
end DelayedHopf
