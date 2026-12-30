module

public import HopfSolutions.Proof.PlainModes

/-! One-dimensional integral bounds for a translated Gaussian or a decaying exponential along a backward leg. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Contour


variable {l C d α η : ℝ} {z : ℂ} {f : ℂ → ℝ}

def length (z : ℂ) (α l : ℝ) (f : ℂ → ℝ) :=
  ∫ t in (0:ℝ)..l, f (back z α t)

lemma length_nonneg (hl : 0 ≤ l) (hf : ∀ w, 0 ≤ f w) :
    0 ≤ length z α l f :=
  intervalIntegral.integral_nonneg hl fun _ _ => hf _

lemma length_mul (z : ℂ) (α l : ℝ) (C : ℝ) (f : ℂ → ℝ) :
    length z α l (fun w => C*f w) = C * length z α l f :=
  intervalIntegral.integral_const_mul _ _

lemma length_add {g : ℂ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    length z α l (fun w => f w+g w) = length z α l f+length z α l g := by
  have hb : Continuous (back z α) := by unfold back; fun_prop
  exact intervalIntegral.integral_add ((hf.comp hb).intervalIntegrable ..)
    ((hg.comp hb).intervalIntegrable ..)

lemma length_le {g : ℝ → ℝ} (hl : 0 ≤ l) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t ∈ Icc 0 l, f (back z α t) ≤ g t) :
    length z α l f ≤ ∫ t in (0:ℝ)..l, g t := by
  have hb : Continuous (back z α) := by unfold back; fun_prop
  exact intervalIntegral.integral_mono_on hl ((hf.comp hb).intervalIntegrable ..)
    (hg.intervalIntegrable ..) h

lemma exponential_length (hl : 0 ≤ l) (hd : 0 < d) (hc : 0 ≤ C) (hf : Continuous f)
    (h : ∀ t ∈ Icc 0 l, f (back z α t) ≤ C*Real.exp (-t/d)) :
    length z α l f ≤ C*d := by
  have hu : -(1/d) < 0 := by exact neg_lt_zero.mpr (by positivity)
  have hi := integrableOn_exp_mul_Ioi hu 0
  have hm : length z α l f ≤ ∫ t in (0:ℝ)..l, C * Real.exp (-(1/d)*t) := by
    refine length_le hl hf (by fun_prop) (fun t ht => (h t ht).trans_eq ?_)
    rw [show -t/d=-(1/d)*t by ring]
  refine hm.trans ?_
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le hl]
  apply mul_le_mul_of_nonneg_left _ hc
  refine (setIntegral_mono_set (s := Ioc 0 l) hi (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
    (Filter.Eventually.of_forall fun _ h => h.1)).trans_eq ?_
  rw [integral_exp_mul_Ioi hu]
  simp

def bellCost (d : ℝ) := Real.sqrt (π/d)

lemma gaussian_length (hl : 0 ≤ l) (hd : 0 < d) (he : 0 < η) (hc : 0 ≤ C) (hf : Continuous f)
    {u : ℝ} (h : ∀ t ∈ Icc 0 l, f (back z α t) ≤ C*Real.exp (-d*(t-u)^2/eps η)) :
    length z α l f ≤ C*(η^2*bellCost d) := by
  have hp := eps_pos he
  have hi := (integrable_exp_neg_mul_sq (div_pos hd hp)).comp_sub_right u
  have hm : length z α l f ≤ ∫ t in (0:ℝ)..l, C * Real.exp (-(d/eps η)*(t-u)^2) := by
    refine length_le hl hf (by fun_prop) (fun t ht => (h t ht).trans_eq ?_)
    rw [show -d*(t-u)^2/eps η = -(d/eps η)*(t-u)^2 by ring]
  refine hm.trans ?_
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le hl]
  apply mul_le_mul_of_nonneg_left _ hc
  refine (setIntegral_le_integral hi (Filter.Eventually.of_forall fun _ =>
    (Real.exp_pos _).le)).trans_eq ?_
  rw [integral_sub_right_eq_self (fun x : ℝ => Real.exp (-(d/eps η)*x^2)) u,
    integral_gaussian,show π / (d / eps η) = (η^2)^2 * (π/d) by unfold eps; field_simp,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (sq_nonneg _)]
  rfl

end Contour
end DelayedHopf
