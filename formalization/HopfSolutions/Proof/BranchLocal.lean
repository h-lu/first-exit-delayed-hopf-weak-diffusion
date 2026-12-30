module

public import HopfSolutions.Proof.RebuildFinal
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-! A regular coordinate for the inverse at its cubic singularity, including the branch choice. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Branch

open Hyperbolic Slit Carrier

variable {a : Data} {η χ χ₀ c B T b x P Q : ℝ} {z w v : ℂ} {i : Side} {u : State}


def cbrt (z : ℂ) := Complex.exp (Complex.log z / 3)

lemma cbrt_ne (z : ℂ) : cbrt z ≠ 0 := Complex.exp_ne_zero _

lemma cbrt_analytic (h : z ∈ Complex.slitPlane) : AnalyticAt ℂ cbrt z := by
  have := Geometry.log_analytic h
  unfold cbrt
  fun_prop

lemma cbrt_real {r : ℝ} (hr : 0 < r) : cbrt r = (cube r:ℂ) := by
  rw [cbrt,← Complex.ofReal_log hr.le,cube,Real.rpow_eq_pow,Real.rpow_def_of_pos hr,Complex.ofReal_exp,
    Complex.ofReal_mul]
  push_cast
  congr 1
  ring

lemma cbrt_scale {r : ℝ} (hr : 0 < r) (hz : z ≠ 0) :
    cbrt ((r:ℂ)*z) = (cube r:ℂ) * cbrt z := by
  rw [← cbrt_real hr,cbrt,cbrt,cbrt,Complex.log_ofReal_mul hr hz,
    ← Complex.ofReal_log hr.le,add_div,Complex.exp_add]

lemma cbrt_norm (hz : z ≠ 0) : ‖cbrt z‖ = cube ‖z‖ := by
  rw [cbrt,Complex.norm_exp,cube,Real.rpow_eq_pow,Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]
  congr 1
  norm_num [div_eq_mul_inv,Complex.log_re]

def coord (z : ℂ) := z * cbrt (unit3 z / 6)

@[simp] lemma coord_zero : coord 0 = 0 := by simp [coord]

lemma unit_reg : AnalyticAt ℂ (fun z => cbrt (unit3 z / 6)) 0 := by
  have hm : unit3 0 / 6 ∈ Complex.slitPlane := by
    rw [unit3_zero,Complex.mem_slitPlane_iff]
    norm_num [div_eq_mul_inv]
  exact (cbrt_analytic hm).comp (f := fun z => unit3 z / 6) (unit3_analytic.div_const)

lemma coord_reg : AnalyticAt ℂ coord 0 := analyticAt_id.mul unit_reg

lemma coord_deriv : deriv coord 0 ≠ 0 := by
  have h := ((hasDerivAt_id' (0:ℂ)).mul unit_reg.differentiableAt.hasDerivAt).deriv
  change deriv ((fun x : ℂ => x) * fun z => cbrt (unit3 z / 6)) 0 ≠ 0
  rw [h,one_mul,zero_mul,add_zero]
  exact cbrt_ne _

def inverse := coord_reg.hasStrictDerivAt.localInverse coord _ _ coord_deriv

lemma inverse_left : ∀ᶠ z in 𝓝 (0:ℂ), inverse (coord z) = z :=
  coord_reg.hasStrictDerivAt.eventually_left_inverse coord_deriv

@[simp] lemma inverse_zero : inverse 0 = 0 := by simpa using inverse_left.self_of_nhds

lemma inverse_reg : AnalyticAt ℂ inverse 0 := by
  have h := coord_reg.analyticAt_localInverse coord_deriv
  rw [coord_zero] at h
  exact h


lemma argument_difference (hu : z ∈ U) :
    |3*z.arg - (f z).arg| ≤ 3*π/2 := by
  have h₁ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu.1))
  have h₂ := abs_le.mp (Complex.abs_arg_le_pi (f z))
  have he : 0 ≤ (f z).arg ↔ 0 ≤ z.arg := by
    rw [Complex.arg_nonneg_iff,Complex.arg_nonneg_iff,f_im,
      mul_nonneg_iff_of_pos_right (sub_pos.mpr hu.2.2)]
  rcases le_or_gt 0 z.arg with h|h
  · exact abs_le.mpr ⟨by linarith [Real.pi_pos],by linarith [he.mpr h]⟩
  exact abs_le.mpr ⟨by linarith [not_le.mp (mt he.mp h.not_ge)],by linarith [Real.pi_pos]⟩

lemma coord_eq : ∀ᶠ z in 𝓝 (0:ℂ), z ∈ U → coord z = cbrt (f z) := by
  have hm : unit3 0 / 6 ∈ Complex.slitPlane := by
    rw [unit3_zero,Complex.mem_slitPlane_iff]
    norm_num [div_eq_mul_inv]
  have ht : ContinuousAt (fun z => unit3 z / 6) 0 := unit3_analytic.continuousAt.div_const _
  have h₀ : |(unit3 0 / 6).arg| < π/2 := by
    rw [unit3_zero,Complex.abs_arg_lt_pi_div_two_iff]
    norm_num [div_eq_mul_inv]
  filter_upwards [ht.eventually (Complex.isOpen_slitPlane.mem_nhds hm),
    ((Complex.continuousAt_arg hm).comp (f := fun z => unit3 z / 6) ht).abs.eventually (gt_mem_nhds h₀)] with z hs hg hu
  have hn : z ≠ 0 := fun h => by have := hu.1; simp [h] at this
  have hq : f z ≠ 0 := Complex.slitPlane_ne_zero (maps hu)
  have he : 3 * Complex.log z + Complex.log (unit3 z / 6) = Complex.log (f z) := by
    apply exp_eq_small
    · rw [Complex.exp_add,show (3:ℂ) = ((3:ℕ):ℂ) by norm_num,Complex.exp_nat_mul,
        Complex.exp_log hn,Complex.exp_log (Complex.slitPlane_ne_zero hs),Complex.exp_log hq,f_eq]
      ring
    have hh := abs_le.mp (argument_difference hu)
    change |(unit3 z / 6).arg| < π/2 at hg
    simp only [Complex.add_im,Complex.mul_im,Complex.log_im]
    norm_num
    exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hg).1],by linarith [(abs_lt.mp hg).2]⟩
  rw [coord,cbrt,cbrt,← he,show (3 * Complex.log z + Complex.log (unit3 z / 6))/3 =
    Complex.log z + Complex.log (unit3 z / 6)/3 by ring,Complex.exp_add,Complex.exp_log hn]

lemma root_eq : ∀ᶠ w in 𝓝[Complex.slitPlane] 0, inverse (cbrt w) = root w := by
  filter_upwards [root_zero.eventually coord_eq,root_zero.eventually inverse_left,
    self_mem_nhdsWithin] with w he hl hm
  rw [← root_right hm,← he (root_mem hm),hl,root_right hm]

end Branch
end DelayedHopf
