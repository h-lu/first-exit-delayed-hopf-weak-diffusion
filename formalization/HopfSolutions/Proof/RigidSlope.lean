module

public import HopfSolutions.Proof.TransferPoints

/-! Logarithmic derivatives of theta waves along recurrent vertical translations. -/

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

def drift : ℂ := -2*π*I
lemma drift_ne : drift ≠ 0 := by
  unfold drift
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
    Complex.I_ne_zero

lemma shifted_log (hf : Law τ b f) (n : ℤ) (hz : f z ≠ 0) :
    logDeriv f (z+n*τ) = drift*n + logDeriv f z := by
  have he : (fun w : ℂ => f (w+n*τ)) = multiplier τ b n * f :=
    funext fun w => hf.shift_int n w
  have hd : HasDerivAt (multiplier τ b n) (multiplier τ b n z * (drift*n)) z := by
    convert (((((hasDerivAt_id' z).add_const b).const_mul (2*(n:ℂ))).const_add
      ((n:ℂ)^2*τ)).const_mul (-π*I)).cexp using 1
    · funext t; simp [multiplier]
    simp [multiplier,drift]; ring
  have hn : multiplier τ b n z ≠ 0 := Complex.exp_ne_zero _
  have ht : logDeriv f (z+n*τ) = logDeriv (fun w => f (w+n*τ)) z := by
    rw [logDeriv_apply,logDeriv_apply,((hf.diff _).hasDerivAt.comp_add_const z (n*τ)).deriv]
  rw [ht,he,logDeriv_mul z hn hz hd.differentiableAt (hf.diff z),logDeriv_apply,hd.deriv,
    mul_div_cancel_left₀ _ hn]

lemma periodic_log (hf : Law τ b f) (m : ℤ) (z : ℂ) :
    logDeriv f (z+m) = logDeriv f z := by
  have hd := ((hf.diff _).hasDerivAt.comp_add_const z m)
  rw [show (fun w : ℂ => f (w+m)) = f from funext (periodic_int hf m)] at hd
  rw [logDeriv_apply,logDeriv_apply,hd.deriv,periodic_int hf]

lemma up_log (hf : Law τ b f) (x : ℝ) {n m : ℤ} {r : ℝ}
    (hr : (n:ℝ)*τ.re = m+r) (hx : f (x-r) ≠ 0) :
    logDeriv f (Theta.up τ n x) = drift*n + logDeriv f (x-r) := by
  have he : Theta.up τ n x = (x - n*(τ.re:ℂ)) + n*τ := by
    unfold Theta.up
    linear_combination (n:ℂ) * (Complex.re_add_im τ)
  have h₁ : (n:ℂ)*τ.re = m + (r:ℂ) := by exact_mod_cast hr
  rw [he,h₁,show (x:ℂ) - (m + (r:ℂ)) = x-r+((-m:ℤ):ℂ) by push_cast; ring,
    shifted_log hf n (by rw [periodic_int hf]; exact hx),periodic_log hf]


def Slope (Z : ℕ → ℂ) (N : ℕ → ℤ) (f : ℂ → ℂ) (c : ℂ) :=
  (∀ᶠ k in atTop, f (Z k) ≠ 0) ∧
    Tendsto (fun k => logDeriv f (Z k)/(N k:ℂ)) atTop (𝓝 c)

structure Rising (N : ℕ → ℤ) : Prop where
  inverse : Tendsto (fun k => (N k:ℂ)⁻¹) atTop (𝓝 0)
  ne : ∀ᶠ k in atTop, (N k:ℂ) ≠ 0

lemma rising (h : Tendsto (fun k => (N k:ℝ)) atTop atTop) : Rising N := by
  refine ⟨?_,?_⟩
  have ht := Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_inv_atTop_zero.comp h)
  · simpa [Function.comp_def] using ht
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with k hk
  exact_mod_cast hk.ne'

lemma Rising.neg (h : Rising N) : Rising (fun k => -N k) :=
  ⟨by simpa using h.inverse.neg, by simpa using h.ne⟩

lemma analytic_log (hf : Differentiable ℂ f) (hz : f z ≠ 0) :
    AnalyticAt ℂ (logDeriv f) z := (hf.analyticAt z).deriv.div (hf.analyticAt z) hz

lemma shifted_slope (hf : Law τ b f) (hx : f x ≠ 0) (hn : Rising N) (hr : Returns N τ.re) :
    Slope (fun k => Theta.up τ (N k) x) N f drift := by
  obtain ⟨r,ht,he⟩ := hr
  have h₁ : Tendsto (fun k => (x:ℂ)-r k) atTop (𝓝 (x:ℂ)) := by
    simpa [Function.comp_def] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp ht).const_sub (x:ℂ)
  have hu := (hf.diff.continuous.continuousAt.tendsto.comp h₁).eventually_ne hx
  refine ⟨?_,?_⟩
  · filter_upwards [hu] with k hk
    obtain ⟨m,hm⟩ := he k
    rw [Theta.vertical hf hm]
    exact mul_ne_zero (Complex.exp_ne_zero _) hk
  have hh := (((analytic_log hf.diff hx).continuousAt.tendsto.comp h₁).mul hn.inverse).const_add drift
  rw [mul_zero,add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [hu,hn.ne] with k hk hK'
  obtain ⟨m,hm⟩ := he k
  rw [up_log hf x hm hk,add_div,mul_div_cancel_right₀ _ hK',div_eq_mul_inv]
  rfl

end Rigidity
end DelayedHopf
