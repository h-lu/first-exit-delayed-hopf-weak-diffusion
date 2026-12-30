module

public import HopfSolutions.Proof.RigidDifferentiate
public import HopfSolutions.Proof.ClockGerm

/-! A locally fixed phase forces the clock to have the meromorphic logarithmic derivative. -/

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

def phaseTerm (a : Data) (T : ℂ → ℂ) (z : ℂ) :=
  Complex.exp (coeff a.p * Complex.log (2 * a.M * T z))

def Fixed (a : Data) (P Q C T : ℂ → ℂ) (c z : ℂ) : Prop :=
  C z * C z * phaseTerm a T z = c * (P z * Q z)

lemma phase_analytic (ht : AnalyticAt ℂ T z) (hh : 2*a.M*T z ∈ Complex.slitPlane) :
    AnalyticAt ℂ (phaseTerm a T) z := by
  have hm : AnalyticAt ℂ (fun w => 2*a.M*T w) z := analyticAt_const.mul ht
  exact (analyticAt_const.mul ((Geometry.log_analytic hh).comp (f := fun w => 2*a.M*T w) hm)).cexp

lemma phase_log (ht : AnalyticAt ℂ T z) (hh : 2*a.M*T z ∈ Complex.slitPlane) :
    logDeriv (phaseTerm a T) z = coeff a.p * logDeriv T z := by
  have hd := ((ht.differentiableAt.hasDerivAt.const_mul (2*a.M:ℂ)).clog hh).const_mul (coeff a.p)
  have hm := left_ne_zero_of_mul (Complex.slitPlane_ne_zero hh)
  exact (log_exp hd).trans (congrArg (coeff a.p * ·) (mul_div_mul_left _ _ hm))

lemma fixed_flux (hp : 0 < a.p) (e : Entire P Q C)
    (h : Live P Q C x) (ht : AnalyticAt ℂ T x)
    (hh : 2*a.M*T x ∈ Complex.slitPlane) (he : ∀ᶠ y : ℝ in 𝓝 x, Fixed a P Q C T c y) :
    logDeriv T x = flux a.p P Q C x := by
  have hv := phase_analytic ht hh
  have hn : phaseTerm a T x ≠ 0 := Complex.exp_ne_zero _
  have hc : c ≠ 0 := left_ne_zero_of_mul (show c * (P x * Q x) ≠ 0 by
    rw [← show C x * C x * phaseTerm a T x = _ from he.self_of_nhds]
    exact mul_ne_zero (mul_ne_zero h.both h.both) hn)
  have hl : AnalyticAt ℂ (C * C * phaseTerm a T) x :=
    ((e.both.analyticAt _).mul (e.both.analyticAt _)).mul hv
  have hr : AnalyticAt ℂ (fun w => c * (P*Q) w) x :=
    analyticAt_const.mul ((e.left.analyticAt _).mul (e.right.analyticAt _))
  have hd := log_agree (complex_germ hl hr he)
  rw [logDeriv_const_mul _ _ hc, logDeriv_mul _ h.left h.right (e.left _) (e.right _),
    logDeriv_mul _ (show (C*C) (x:ℂ) ≠ 0 from mul_ne_zero h.both h.both) hn
      ((e.both.mul e.both) _) hv.differentiableAt,
    logDeriv_mul _ h.both h.both (e.both _) (e.both _),phase_log ht hh] at hd
  unfold flux
  apply (eq_div_iff (coeff_ne hp)).mpr
  linear_combination hd

lemma fixed_diagonal (e : Entire P Q C)
    (h : Live P Q C x) (ht : AnalyticAt ℂ T x) (ht' : T x ≠ 0)
    (hg : logDeriv T x = flux p P Q C x)
    (he : ∀ᶠ y : ℝ in 𝓝 x, T y * P y = (1:ℂ)/6) :
    flux p P Q C x + logDeriv P x = 0 := by
  have ha : AnalyticAt ℂ (T*P) x := ht.mul (e.left.analyticAt _)
  have hb : AnalyticAt ℂ (fun _ : ℂ => (1:ℂ)/6) x := analyticAt_const
  have hd := log_agree (complex_germ ha hb he)
  rw [logDeriv_mul _ ht' h.left ht.differentiableAt (e.left _),hg] at hd
  simpa [logDeriv_apply] using hd

end Rigidity
end DelayedHopf
