module

public import HopfSolutions.Proof.SpinRates
public import HopfSolutions.Proof.AmpFactor
public import HopfSolutions.Proof.AmpControl

/-! An integrating factor for the decaying transient on a logarithmic interval. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Spin

open Tracks Spectral Passage Growth
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X : Space} {u : Trajectory} {i : Channel} {j n : ℤ} {d m : ℕ} {S : Finset ℤ}
variable {P Q J W : Jet} {U V : ℝ → Jet} {I : Set ℝ} {f g : ℕ → ℂ}

open Fast Band
variable {T₁ ε δ H L₀ A₀ B₀ K₀ : ℝ} {ζ : ℂ} {F : Fast.System}
variable {Y Z : ℝ → Jet} {q : ℝ → ℂ}
variable {α β₀ γ e d₀ d₁ v₀ : ℝ} {ξ ζ₀ z₀ z₁ c₀ c₁ : ℂ}
variable {V₀ : Variations} {I₀ : Set ℝ} {S₀ : Finset ℤ}

def fall (p t : ℝ) := Real.exp (-2*p*t)
def boost (p k e t : ℝ) := Real.exp (k*(e*t+(1-fall p t)/(2*p)))
def scale (p k e t : ℝ) := k*(e+fall p t)
def fence (p k e c A B D x t : ℝ) :=
  ((A+B*(t-x))*Real.exp (-c*(t-x)) + D)*boost p k e (t-x)
def supply (c B D x t : ℝ) := B*Real.exp (-c*(t-x)) + c*D

lemma fall_pos (p t) : 0 < fall p t := Real.exp_pos _
lemma fall_le (hp : 0 < p) (ht : 0 ≤ t) : fall p t ≤ 1 :=
  Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hp.le ht])

lemma boost_deriv (hp : 0 < p) (k e x t) :
    HasDerivAt (fun s => boost p k e (s-x))
      (scale p k e (t-x)*boost p k e (t-x)) t := by
  have ht := (hasDerivAt_id' t).sub_const x
  have hd := (ht.const_mul (-2*p)).exp
  have hh := (((ht.const_mul e).add ((hd.const_sub 1).div_const (2*p))).const_mul k).exp
  convert hh using 1
  · rfl
  simp only [scale,boost,fall,Pi.add_apply]
  field_simp

lemma fence_deriv (hp : 0 < p) (k e c A B D x t) :
    HasDerivAt (fence p k e c A B D x)
      ((-c+scale p k e (t-x))*fence p k e c A B D x t +
        supply c B D x t*boost p k e (t-x)) t := by
  have ht := (hasDerivAt_id' t).sub_const x
  have hh := (((((ht.const_mul B).const_add A).mul (ht.const_mul (-c)).exp).add_const D).mul
    (boost_deriv hp k e x t))
  convert hh using 1
  · rfl
  simp only [supply,fence,Pi.mul_apply]
  ring

lemma fence_start (p k e c A B D x) :
    fence p k e c A B D x x = A+D := by simp [fence,boost,fall]


structure Span (p k e x T : ℝ) : Prop where
  pos : 0 < p
  fee : 0 ≤ k
  small : 0 ≤ e
  start : x ≤ T
  length : e*(T-x) ≤ 1

namespace Span
variable (h : Span p k e x T)
include h

lemma bound (ht : t ∈ Icc x T) :
    boost p k e (t-x) ∈ Icc 1 (Amplify.charge p k) := by
  have hp := h.pos
  have hl := sub_nonneg.mpr ht.1
  refine ⟨Real.one_le_exp (mul_nonneg h.fee (add_nonneg (mul_nonneg h.small hl)
    (div_nonneg (sub_nonneg.mpr (fall_le hp hl)) (by positivity)))),?_⟩
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ h.fee
  exact add_le_add ((mul_le_mul_of_nonneg_left (sub_le_sub ht.2 (le_refl x))
    h.small).trans h.length) (div_le_div_of_nonneg_right
      (sub_le_self _ (fall_pos ..).le) (by positivity))

lemma scale_le (ht : t ∈ Icc x T) : scale p k e (t-x) ≤ k*(e+1) :=
  mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (fall_le h.pos (sub_nonneg.mpr ht.1))) h.fee

end Span

end Spin
end DelayedHopf
