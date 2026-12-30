module

public import HopfSolutions.Proof.DriftMatrix

/-! Full sequence norm estimate for the difference after removal of the common linear term. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Drift

open Bromwich
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {x y v t s r α ν B C D L K : ℝ} {w b c z : ℂ} {n : ℤ}
variable {P Q R S : Spectrum} {f g : ℝ → ℂ} {F G : ℝ → E}

open Arc

def Leading (P R : Spectrum) (z : ℂ) := Err (fun x => P x-R x-(z*x) • e)

lemma leading_of_slopes (hp : Weak w P Q) (hr : Weak w R S)
    (ht : Err (fun x => high ((P-R) x)))
    (h : Slope (coeff (P-R) 1) z) (k : Slope (coeff (P-R) (-1)) z) :
    Leading P R z := by
  obtain ⟨A,hA,h⟩ := h
  obtain ⟨B,hB,k⟩ := k
  obtain ⟨C,hC,ht⟩ := ht
  refine ⟨(A+B)*2+C,by positivity,?_⟩
  filter_upwards [small,h,k,ht] with x hx hu hv ht'
  have hx' := Ioo_subset_Icc_self hx
  apply (((hp.parity x hx').sub (hr.parity x hx')).sub
    (shape_e.scale (z*x)).parity).bound.trans
  have h₁ : ∀ n, |n| = 1 → ‖(P x-R x-(z*x) • e) n‖ ≤ (A+B)*pow7 x := by
    intro n hn
    rw [Arc.sub_apply,Arc.smul_apply,e,twin_apply one_pos,ite_eq_left hn,mul_one]
    rcases le_total 0 n with hg|hg
    · rw [abs_of_nonneg hg] at hn
      rw [hn]
      exact hu.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) (pow7_nn hx'.1))
    rw [abs_of_nonpos hg] at hn
    rw [show n = -1 by omega]
    exact hv.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (pow7_nn hx'.1))
  have h₂ : ‖high (P x-R x-(z*x) • e)‖ ≤ C*pow7 x := by
    rw [map_sub,map_smul,high_e,smul_zero,sub_zero]
    exact ht'
  exact (add_le_add (fund_norm_le h₁) h₂).trans_eq (by ring)

lemma slopes (hp : Weak w P Q) (hq : Weak b Q P) (hr : Weak w R S) (hs : Weak b S R) :
    ∃ z : ℂ, Leading P R z ∧ Leading Q S z := by
  have a : ContinuousOn (P-R) (Icc 0 1) := hp.cont.sub hr.cont
  have b : ContinuousOn (Q-S) (Icc 0 1) := hq.cont.sub hs.cont
  have e₁ (n) : coeff (P-R) n 0 = 0 := by simp [coeff,hp.zero,hr.zero]
  have e₂ (n) : coeff (Q-S) n 0 = 0 := by simp [coeff,hq.zero,hs.zero]
  have h₁ := cell_err hp hq hr hs (n := 1) (by decide)
  have h₂ := cell_err hp hq hr hs (n := -1) (by decide)
  have h₃ := cell_err hq hp hs hr (n := 1) (by decide)
  have h₄ := cell_err hq hp hs hr (n := -1) (by decide)
  obtain ⟨z,h,k,l,m⟩ := matrix (cont_coeff a 1) (cont_coeff a (-1)) (cont_coeff b 1)
    (cont_coeff b (-1)) (e₁ _) (e₁ _) (e₂ _) (e₂ _) h₁ h₂ h₃ h₄
  exact ⟨z,leading_of_slopes hp hr (tail_err hp hq hr hs) h k,
    leading_of_slopes hq hs (tail_err hq hp hs hr) l m⟩

end Drift
end DelayedHopf
