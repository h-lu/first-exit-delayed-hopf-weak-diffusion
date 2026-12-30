module

public import HopfSolutions.Proof.RigidProducts

/-! The logarithmic derivative of the phase and the two rates in the duration identity. -/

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

def coeff (p : ℝ) := -2*I*p

def flux (p : ℝ) (P Q C : ℂ → ℂ) (z : ℂ) :=
  (logDeriv P z + logDeriv Q z - 2*logDeriv C z) / coeff p

def denom (p : ℝ) (P Q C : ℂ → ℂ) (z : ℂ) :=
  flux p P Q C z + 3*logDeriv (P-Q) z - logDeriv P z - logDeriv Q z

def numer (P Q : ℂ → ℂ) (z : ℂ) :=
  (P z - Q z)^2/(2*P z*Q z)*(logDeriv P z - logDeriv Q z)

def exponent (p : ℝ) (P Q C : ℂ → ℂ) (z : ℂ) :=
  Theta.R (P z) (Q z) - numer P Q z / denom p P Q C z

lemma coeff_ne (hp : 0 < p) : coeff p ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hp.ne')

lemma drift_double : drift+drift ≠ 0 := by
  rw [← two_mul]
  exact mul_ne_zero two_ne_zero drift_ne

lemma ratio_sub (hP : Differentiable ℂ P) (hQ : Differentiable ℂ Q)
    (h₁ : P z ≠ 0) (h₂ : Q z ≠ 0) (hd : w ≠ 0) (hv : c ≠ 0) :
    logDeriv (P-Q) z / w =
    ((P z/c)*(logDeriv P z/w) - (Q z/c)*(logDeriv Q z/w))/(P z/c-Q z/c) := by
  rw [← sub_div,logDeriv_apply,logDeriv_apply,logDeriv_apply,Pi.sub_apply,
    deriv_sub (hP z) (hQ z)]
  by_cases h : P z - Q z = 0
  · rw [h,zero_div,div_zero,div_zero,zero_div]
  field_simp

namespace Return
variable (h : Return x P Q C Z N D)
include h

lemma distinct (hn : P x ≠ Q x) : ∀ᶠ k in atTop, P (Z k) ≠ Q (Z k) := by
  filter_upwards [(h.left.sub h.right).eventually_ne (sub_ne_zero.mpr hn)] with k hk
  exact fun he => hk (by rw [he,sub_self])

lemma diff_slope (hP : Differentiable ℂ P) (hQ : Differentiable ℂ Q)
    (hn : P x ≠ Q x) : Slope Z N (P-Q) (drift+drift) := by
  have ht := ((h.left.mul h.first.2).sub (h.right.mul h.second.2)).div
    (h.left.sub h.right) (sub_ne_zero.mpr hn)
  rw [← sub_mul,mul_div_cancel_left₀ _ (sub_ne_zero.mpr hn)] at ht
  refine ⟨(h.distinct hn).mono fun _ hk => sub_ne_zero.mpr hk,ht.congr' ?_⟩
  filter_upwards [h.first.1,h.second.1,h.rising.ne] with k hk hq hv
  exact (ratio_sub hP hQ hk hq hv (Complex.ofReal_ne_zero.mpr (h.pos k).ne')).symm

lemma flux_limit (p : ℝ) :
    Tendsto (fun k => flux p P Q C (Z k)/(N k:ℂ)) atTop (𝓝 0) := by
  have ht := ((h.first.2.add h.second.2).sub (h.both.2.const_mul 2)).div_const (coeff p)
  rw [two_mul,sub_self,zero_div] at ht
  exact ht.congr fun k => by unfold flux; ring

lemma denom_limit (hP : Differentiable ℂ P) (hQ : Differentiable ℂ Q) (hn : P x ≠ Q x)
    (p : ℝ) :
    Tendsto (fun k => denom p P Q C (Z k)/(N k:ℂ)) atTop (𝓝 (drift+drift)) := by
  have ht := (((h.flux_limit p).add ((h.diff_slope hP hQ hn).2.const_mul 3)).sub
    h.first.2).sub h.second.2
  rw [show 0+3*(drift+drift)-(drift+drift)-(drift+drift) = drift+drift by ring] at ht
  exact ht.congr fun k => by unfold denom; ring
end Return


namespace Return
variable (h : Return x P Q C Z N D)
include h

lemma scaled_ratio (h₂ : Q x ≠ 0) :
    Tendsto (fun k => P (Z k)/Q (Z k)) atTop (𝓝 (P x/Q x)) :=
  (h.left.div h.right h₂).congr fun k => div_div_div_cancel_right₀
    (Complex.ofReal_ne_zero.mpr (h.pos k).ne') _ _

lemma R_limit (h₁ : P x ≠ 0) (h₂ : Q x ≠ 0) :
    Tendsto (fun k => Theta.R (P (Z k)) (Q (Z k))) atTop (𝓝 (Theta.R (P x) (Q x))) := by
  have ht := ((h.left.pow 2).sub (h.right.pow 2)).div ((h.left.const_mul 2).mul h.right)
    (mul_ne_zero (mul_ne_zero two_ne_zero h₁) h₂)
  refine ht.congr' ?_
  filter_upwards [h.first.1,h.second.1] with k hk hl
  have hh := Complex.ofReal_ne_zero.mpr (h.pos k).ne'
  simp only [Pi.div_apply, Theta.R]
  field_simp

lemma numerator_limit (h₁ : P x ≠ 0) (h₂ : Q x ≠ 0) :
    Tendsto (fun k => numer P Q (Z k)/(N k:ℂ)) atTop (𝓝 0) := by
  have ht := (((h.left.sub h.right).pow 2).div ((h.left.const_mul 2).mul h.right)
    (mul_ne_zero (mul_ne_zero two_ne_zero h₁) h₂)).mul (h.first.2.sub h.second.2)
  rw [sub_self,mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [h.first.1,h.second.1,h.rising.ne] with k hk hl hv
  have hh := Complex.ofReal_ne_zero.mpr (h.pos k).ne'
  simp only [Pi.div_apply, numer]
  field_simp

lemma exponent_limit (hP : Differentiable ℂ P) (hQ : Differentiable ℂ Q)
    (h₁ : P x ≠ 0) (h₂ : Q x ≠ 0) (hn : P x ≠ Q x) (p : ℝ) :
    Tendsto (fun k => exponent p P Q C (Z k)) atTop (𝓝 (Theta.R (P x) (Q x))) := by
  have ht := (h.R_limit h₁ h₂).sub ((h.numerator_limit h₁ h₂).div
    (h.denom_limit hP hQ hn p) drift_double)
  rw [zero_div,sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [h.rising.ne] with k hk
  rw [Pi.div_apply,div_div_div_cancel_right₀ hk]
  rfl
end Return

end Rigidity
end DelayedHopf
