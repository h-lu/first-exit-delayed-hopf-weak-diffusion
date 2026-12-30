module

public import HopfSolutions.Proof.LapTriple

/-! Endpoint-integrable inner slices of the Dirichlet average. -/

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

variable {R : Spectrum}

lemma slice_factor (hx : 0 < x) (hu : u ∈ Icc (0:ℝ) r) :
    x * ((rootK (u*x))⁻¹ * (rootK ((r-u)*x))⁻¹) = 1/6 * Arc.edge r u := by
  rw [← mul_inv,root_part hx.le hu.1,root_part hx.le (sub_nonneg.mpr hu.2),
    mul_mul_mul_comm,← sq,root_sq _ hx.le,← Real.sqrt_mul hu.1,Arc.edge]
  simp only [mul_inv]
  field_simp

lemma slice_int (hq : Continuous Q) (hr : Continuous R) (hx : 0 < x) (hs : 0 < r) :
    IntervalIntegrable (fun u => (x:ℂ) • Arc.mul (rawOdd Q (u*x))
      (rawOdd R (r*x-u*x))) volume 0 r := by
  have hc : Continuous (fun u => Arc.mul (Q (u*x)) (R ((r-u)*x))) :=
    (Arc.mul.continuous.comp (hq.comp (by fun_prop))).clm_apply (hr.comp (by fun_prop))
  have ht := ((Arc.edge_int hs).smul_continuousOn hc.continuousOn).smul (1/6:ℂ)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hs.le] at ht ⊢
  apply ht.congr_fun _ measurableSet_Ioo
  intro u hu
  have ha : 0 ≤ (r-u)*x := mul_nonneg (sub_nonneg.mpr hu.2.le) hx.le
  dsimp only [Pi.smul_apply]
  rw [← sub_mul,rawOdd,rawOdd,positive_basis (mul_nonneg hu.1.le hx.le),
    positive_basis ha,map_smul Arc.mul,smul_apply,map_smul,smul_smul,smul_smul]
  have he := congrArg Complex.ofReal (slice_factor hx (Ioo_subset_Icc_self hu))
  push_cast at he
  rw [mul_assoc,he,mul_smul,Complex.coe_smul]
  rfl

lemma triple_slice (P : Spectrum) (hq : Continuous Q) (hr : Continuous R)
    (hx : 0 < x) (ht : t ∈ Ioo (0:ℝ) 1) :
    (x:ℂ) • Arc.mul (rawOdd P (t*x)) (product2 Q R (x-t*x)) =
      ((x:ℂ)/(3*rootK x)) • ∫ u in (0:ℝ)..1-t,
        Arc.density (t,u) • Arc.tri P Q R x (t,u) := by
  have he := sub_pos.mpr ht.2
  have hu := mul_pos he hx
  rw [show x-t*x = (1-t)*x by ring,← double_integral _ _ hu]
  erw [rescale_C hx (1-t),← (Arc.mul (rawOdd P (t*x))).intervalIntegral_comp_comm
    (slice_int hq hr hx he),← intervalIntegral.integral_smul,← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le he.le]
  exact fun _ h => triple_entry _ _ _ hx (Ioo_subset_Icc_self ht) h

end Bromwich
end DelayedHopf
