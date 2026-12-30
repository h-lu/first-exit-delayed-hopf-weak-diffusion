module

public import HopfSolutions.Proof.LapLine

/-! Decay of the two horizontal sides of the inversion contour. -/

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

def horizontal (F : ℂ → E) (α γ x v : ℝ) :=
  ∫ u : ℝ in α..γ, liftExp F x (vertical u v)

lemma norm_lift (F : ℂ → E) (γ x v : ℝ) :
    ‖liftExp F x (vertical γ v)‖ = Real.exp (γ*x)*‖F (vertical γ v)‖ := by
  rw [lift_eq,norm_smul,rotate_norm,Real.norm_of_nonneg (Real.exp_pos _).le]

lemma cross_le {u : ℝ} (hu : u ∈ Set.uIcc α γ) (x : ℝ) :
    u*x ≤ (|α|+|γ|)* |x| := by
  apply (le_abs_self _).trans
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [abs_le]
  rcases Set.mem_uIcc.mp hu with ht|ht <;>
    constructor <;> linarith [ht.1,ht.2,le_abs_self α,le_abs_self γ,neg_le_abs α,
      neg_le_abs γ,abs_nonneg α,abs_nonneg γ]

lemma Admissible.horizontal_le (hF : Admissible k B F) (ha : k < α) (hg : k < γ)
    (x : ℝ) (hv : 1 ≤ |v|) :
    ‖horizontal F α γ x v‖ ≤ Real.exp ((|α|+|γ|)* |x|)*(B/|v|)* |γ-α| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro u hu
  have ht := uIoc_subset_uIcc hu
  have hp : k < u := lt_of_lt_of_le (lt_min ha hg) ht.1
  have hn : |v| ≤ ‖vertical u v‖ := by simpa using Complex.abs_im_le_norm (vertical u v)
  rw [norm_lift]
  apply mul_le_mul (Real.exp_le_exp.mpr (cross_le ht x)) _ (norm_nonneg _) (Real.exp_pos _).le
  apply (hF.decay _ (hp.trans_eq (vert_re u v).symm)).trans
  exact div_le_div_of_nonneg_left hF.bound (zero_lt_one.trans_le hv)
    (hn.trans (Real.self_le_rpow_of_one_le (hv.trans hn) (by norm_num)))

lemma Admissible.horizontal_limit (hF : Admissible k B F) (ha : k < α) (hg : k < γ)
    {u : ℝ → ℝ} (hu : Tendsto (fun v => |u v|) atTop atTop) (x : ℝ) :
    Tendsto (fun v => horizontal F α γ x (u v)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ((hu.eventually (eventually_ge_atTop 1)).mono
    fun _ hv => hF.horizontal_le ha hg x hv) ?_
  simpa only [mul_zero,zero_mul] using
    (((tendsto_const_nhds (x := B)).div_atTop hu).const_mul
      (Real.exp ((|α|+|γ|)* |x|))).mul_const |γ-α|

end Bromwich
end DelayedHopf
