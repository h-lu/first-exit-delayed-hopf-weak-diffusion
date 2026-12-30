module

public import HopfSolutions.Proof.AmpControl

/-! An integrating factor with uniformly bounded exponent up to a fixed small amplitude. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Amplify

open Tracks Spectral Passage Growth
variable {a : Data} {b : Setup} {η χ χ₀ c h k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X : Space} {u : Trajectory} {i : Channel} {j n : ℤ} {d m : ℕ} {S : Finset ℤ}
variable {P Q J W : Jet} {U V : ℝ → Jet} {I : Set ℝ} {f g : ℕ → ℂ}

open Fast Band
variable {T₁ ε δ H L₀ A₀ B₀ K₀ : ℝ} {ζ : ℂ} {F : Fast.System}
variable {Y Z : ℝ → Jet} {q : ℝ → ℂ}

open Logistic
variable {e : ℝ}

def factor (p K e x t : ℝ) :=
  Real.exp (K*(e*t+ray p x t ^ 2/(2*p)))

def charge (p K : ℝ) := Real.exp (K*(1+1/(2*p)))
def rate (p K e x t : ℝ) := K*(e + ray p x t ^ 2)
def barrier (p K e x δ t : ℝ) := (δ + K*e*t) * ray p x t * factor p K e x t

lemma factor_deriv (hp : 0 < p) (K e x t) :
    HasDerivAt (factor p K e x) (rate p K e x t * factor p K e x t) t := by
  have hh := (((hasDerivAt_id' t).const_mul e).add
    (((ray_deriv p x t).pow 2).div_const (2*p))).const_mul K
  convert hh.exp using 1
  · rfl
  simp only [rate,factor,Pi.pow_apply]
  norm_num
  field_simp

lemma barrier_deriv (hp : 0 < p) (K e x δ t) :
    HasDerivAt (barrier p K e x δ)
      ((p+rate p K e x t)*barrier p K e x δ t +
        K*e*ray p x t*factor p K e x t) t := by
  have hh := ((((hasDerivAt_id' t).const_mul (K*e)).const_add δ).mul
    (ray_deriv p x t)).mul (factor_deriv hp K e x t)
  convert hh using 1
  · rfl
  simp only [barrier,Pi.mul_apply]
  ring

structure Interval (p K e x T : ℝ) : Prop where
  slope : 0 < p
  ampl : 0 < K
  small : e ∈ Icc (0:ℝ) 1
  start : 0 < x
  time : 0 ≤ T
  stop : ray p x T ≤ 1
  short : e*T ≤ 1

namespace Interval
variable (h₀ : Interval p K e x T)
include h₀

lemma range (ht : t ∈ Icc 0 T) : ray p x t ∈ Icc x 1 := by
  have hp := h₀.slope
  have hx := h₀.start
  exact ⟨le_mul_of_one_le_right hx.le (Real.one_le_exp (mul_nonneg hp.le ht.1)),
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hp.le))
      hx.le).trans h₀.stop⟩

lemma ray_pos (t) : 0 < ray p x t := mul_pos h₀.start (Real.exp_pos _)

lemma price (ht : t ∈ Icc 0 T) : rate p K e x t ≤ 2*K := by
  have hw := (h₀.range ht).2
  have he := h₀.small.2
  have hh : e+ray p x t^2 ≤ 2 := by nlinarith only [he,hw,h₀.ray_pos t]
  rw [rate,mul_comm 2]
  exact mul_le_mul_of_nonneg_left hh h₀.ampl.le

lemma bounded (ht : t ∈ Icc 0 T) : factor p K e x t ∈ Icc 1 (charge p K) := by
  have hp := h₀.slope
  have hk := h₀.ampl
  have he := h₀.small.1
  have ht' := ht.1
  have hw := pow_le_pow_left₀ (h₀.ray_pos t).le (h₀.range ht).2 2
  rw [one_pow] at hw
  refine ⟨Real.one_le_exp (by positivity),Real.exp_le_exp.mpr ?_⟩
  exact mul_le_mul_of_nonneg_left
    (add_le_add ((mul_le_mul_of_nonneg_left ht.2 he).trans h₀.short)
      (div_le_div_of_nonneg_right hw (by positivity))) hk.le

end Interval

end Amplify
end DelayedHopf
