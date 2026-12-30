module

public import HopfSolutions.Proof.RigidExclude

/-! Differentiation of the two rational terms in the product-time identity. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Rigidity

open Theta
open Complex (I)

variable {a : Data} {τ b z c w : ℂ} {x y p ξ α : ℝ}
variable {f g P Q C T : ℂ → ℂ} {N : ℕ → ℤ} {Z : ℕ → ℂ} {D : ℕ → ℝ}

lemma has_R (hP : Differentiable ℂ P) (hQ : Differentiable ℂ Q)
    (h₁ : P z ≠ 0) (h₂ : Q z ≠ 0) :
    HasDerivAt (fun w => R (P w) (Q w))
      (logDeriv P z - logDeriv Q z + numer P Q z) z := by
  have hl := (hP z).hasDerivAt
  have hr := (hQ z).hasDerivAt
  convert ((hl.pow 2).sub (hr.pow 2)).div ((hl.const_mul 2).mul hr)
    (mul_ne_zero (mul_ne_zero two_ne_zero h₁) h₂) using 1
  · rfl
  simp only [numer,logDeriv_apply]
  norm_num
  field_simp
  ring

lemma has_H (hP : Differentiable ℂ P) (hQ : Differentiable ℂ Q)
    (h₁ : P z ≠ 0) (h₂ : Q z ≠ 0) (hn : P z ≠ Q z) :
    HasDerivAt (fun w => H (P w) (Q w))
      (H (P z) (Q z) * (3*logDeriv (P-Q) z - logDeriv P z - logDeriv Q z)) z := by
  have hl := (hP z).hasDerivAt
  have hr := (hQ z).hasDerivAt
  convert ((hl.sub hr).pow 3).div (hl.mul hr) (mul_ne_zero h₁ h₂) using 1
  · rfl
  simp only [H,logDeriv_apply,Pi.sub_apply,deriv_sub (hP z) (hQ z)]
  norm_num
  have hd := sub_ne_zero.mpr hn
  field_simp
  ring

lemma log_exp {u : ℂ} (h : HasDerivAt f u z) :
    logDeriv (fun w => Complex.exp (f w)) z = u := by
  rw [logDeriv_apply,h.cexp.deriv,mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]

lemma derive_duration (e : Entire P Q C) (h : Live P Q C x) (hn : P x ≠ Q x)
    (ht : AnalyticAt ℂ T x) (ht' : T x ≠ 0)
    (hg : logDeriv T x = flux p P Q C x)
    (he : ∀ᶠ y : ℝ in 𝓝 x,
      Complex.exp (Theta.value (T y) (P y) (Q y)) = P y / Q y) :
    numer P Q x = T x * H (P x) (Q x) * denom p P Q C x := by
  have ha := e.left.analyticAt (x:ℂ)
  have hb := e.right.analyticAt (x:ℂ)
  have hr : AnalyticAt ℂ (fun z => R (P z) (Q z)) x :=
    ((ha.pow 2).sub (hb.pow 2)).div ((analyticAt_const.mul ha).mul hb)
      (mul_ne_zero (mul_ne_zero two_ne_zero h.left) h.right)
  have hh : AnalyticAt ℂ (fun z => H (P z) (Q z)) x :=
    ((ha.sub hb).pow 3).div (ha.mul hb) (mul_ne_zero h.left h.right)
  have hc := complex_germ (hr.sub (ht.mul hh)).cexp (ha.div hb h.right) he
  have hd := log_agree hc
  have ht₀ : HasDerivAt T (T x * flux p P Q C x) (x:ℂ) := by
    rw [← hg,logDeriv_apply,mul_div_cancel₀ _ ht']
    exact ht.differentiableAt.hasDerivAt
  have hu := (has_R e.left e.right h.left h.right).sub
    (ht₀.mul (has_H e.left e.right h.left h.right hn))
  change logDeriv (fun w => Complex.exp (R (P w) (Q w) - T w * H (P w) (Q w))) x =
    logDeriv (P/Q) x at hd
  erw [log_exp hu,logDeriv_div _ h.left h.right (e.left _) (e.right _)] at hd
  unfold denom
  linear_combination hd

end Rigidity
end DelayedHopf
