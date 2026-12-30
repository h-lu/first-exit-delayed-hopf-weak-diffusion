module

public import HopfSolutions.Proof.LapOdd

/-! The formula for each Fourier coefficient on every line and continuity at zero. -/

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

def readLine (A : ℂ → Modes) (γ x : ℝ) (n : ℤ) (v : ℝ) :=
  Complex.exp (Complex.I*v*x)*(A (vertical γ v) n - firstOdd (vertical γ v) n)

lemma readLine_eq (A : ℂ → Modes) (γ x : ℝ) (n : ℤ) (v : ℝ) :
    readLine A γ x n v = Arc.atMode n (rotate (missing A) γ x v) := by
  simp only [readLine,Arc.atMode_apply,rotate,Arc.smul_apply,missing,Arc.sub_apply,baseOdd_apply]

namespace Admissible
variable (h : Admissible k B (missing A))
include h

lemma formula (hg : k < γ) (n : ℤ) (x : ℝ) :
    Integrable (readLine A γ x n) ∧ oddField k A x n = fundamentals n +
      (Real.sqrt (6*π*x)*Real.exp (γ*x)/(2*π):ℝ) * ∫ v, readLine A γ x n v := by
  have hi := h.rotate_int hg x
  have he : readLine A γ x n = fun v => Arc.atMode n (rotate (missing A) γ x v) :=
    funext (readLine_eq A γ x n)
  rw [he]
  refine ⟨(Arc.atMode n).integrable_comp hi,?_⟩
  rw [(Arc.atMode n).integral_comp_comm hi,Arc.atMode_apply,oddField,h.recover_eq hg,
    inverse_eq,← Complex.coe_smul,Arc.add_apply,Arc.smul_apply,Arc.smul_apply,Arc.e,Arc.twin_apply one_pos,
    fundamentals,rootK]
  rw [← mul_assoc,← Complex.ofReal_mul,← mul_div_assoc]
  rfl

lemma odd_parity (hn : Even n)
    (he : ∀ z : ℂ, k < z.re → A z n = 0) (x : ℝ) : oddField k A x n = 0 := by
  have h₀ : fundamentals n = 0 := by
    unfold fundamentals
    rcases hn with ⟨j,hj⟩
    exact ite_eq_right (by intro hh; rcases abs_eq (by decide : (0:ℤ) ≤ 1) |>.mp hh with h|h <;> omega)
  obtain ⟨γ,hγ⟩ := exists_gt k
  have ht : ∀ v, readLine A γ x n v = 0 := by
    intro v
    simp only [readLine,he _ (hγ.trans_eq (vert_re γ v).symm),firstOdd,h₀,zero_div,sub_zero,
      mul_zero]
  rw [(h.formula hγ n x).2,h₀]
  simp [ht]

lemma origin_odd : ∃ D > (0:ℝ), ∀ᶠ x in 𝓝[>] (0:ℝ),
    ‖oddField k A x - Arc.e‖ ≤ D*x^(7/8:ℝ) := by
  have hc := verticalCost_nn h.bound
  let D := Real.sqrt (6*π)*(Real.exp 1/(2*π)*verticalCost B)
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨D+1,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,tendsto_inv_nhdsGT_zero.eventually
    (eventually_gt_atTop k)] with x hx hk
  have hp : 0 < x := hx
  rw [oddField,add_sub_cancel_left,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (rootK_pos hp).le]
  apply (mul_le_mul_of_nonneg_left (h.origin hp hk) (rootK_pos hp).le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one :
    D ≤ D+1) (Real.rpow_nonneg hp.le (7/8)))
  unfold D
  rw [rootK,Real.sqrt_mul (by positivity : 0 ≤ 6*π),Real.sqrt_eq_rpow x,
    show (7/8:ℝ) = 1/2+3/8 by norm_num,Real.rpow_add hp]
  exact le_of_eq (by ring)
end Admissible

end Bromwich
end DelayedHopf
