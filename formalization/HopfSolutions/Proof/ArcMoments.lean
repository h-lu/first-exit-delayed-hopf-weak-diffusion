module

public import HopfSolutions.Proof.ArcTriangle
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The moments that fix the logarithmic coefficient and the contraction of the odd equations. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


def ent (x : ℝ) := x*Real.log x
def ent3 (p : Plane) := ent p.1 + ent p.2 + ent (part p)
def ent2 (t : ℝ) := ent t + ent (1-t)

lemma ent_cont : Continuous ent := Real.continuous_mul_log
lemma ent3_cont : Continuous ent3 := by
  have := ent_cont
  unfold ent3 part
  fun_prop
lemma ent2_cont : Continuous ent2 := ent_cont.add (ent_cont.comp (by fun_prop))

lemma ent_square : (∫ t, ent (t^2) ∂unit) = -(2/9) := by
  let F := fun x : ℝ => x*ent (x^2)/3-2*x^3/9
  have hf : Continuous F := by have := ent_cont; unfold F; fun_prop
  have hh : Continuous (fun x : ℝ => ent (x^2)) := ent_cont.comp (by fun_prop)
  have hd (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt F (ent (x^2)) x := by
    have h₁ : HasDerivAt (fun x : ℝ => x^2) (2*x) x := by
      simpa using! (hasDerivAt_id' x).pow 2
    have h₂ := (Real.hasDerivAt_mul_log (pow_pos hx.1 2).ne').comp (h := fun y : ℝ => y^2) x h₁
    convert (((hasDerivAt_id' x).mul h₂).div_const 3).sub
      ((((hasDerivAt_id' x).pow 3).const_mul 2).div_const 9) using 1
    · rfl
    simp only [ent,Function.comp_apply,Nat.cast_ofNat]
    ring
  rw [← integral_unit,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    zero_le_one hf.continuousOn hd (hh.intervalIntegrable ..)]
  norm_num [F,ent]

lemma first_moment : (∫ p, p.1 ∂dir) = 1/3 := by
  rw [first_law (g := fun x => x) continuousOn_id,← integral_unit,integral_pow]
  norm_num

lemma second_moment : (∫ p, p.2 ∂dir) = 1/3 := by
  rw [second_law (g := fun x => x) continuousOn_id,← integral_unit,integral_pow]
  norm_num

lemma third_moment : (∫ p, part p ∂dir) = 1/3 := by
  rw [third_law (g := fun x => x) continuousOn_id,← integral_unit,integral_pow]
  norm_num

lemma entropy_moment : (∫ p, ent3 p ∂dir) = -(2/3) := by
  have h₁ := dir_int (f := fun p => ent p.1) (ent_cont.comp continuous_fst).continuousOn
  have h₂ := dir_int (f := fun p => ent p.2) (ent_cont.comp continuous_snd).continuousOn
  have h₃ := dir_int (f := fun p => ent (part p)) (ent_cont.comp
    (show Continuous part by unfold part; fun_prop)).continuousOn
  unfold ent3
  rw [integral_add (show Integrable (fun p : Plane => ent p.1 + ent p.2) dir from h₁.add h₂) h₃,integral_add h₁ h₂,first_law ent_cont.continuousOn,
    second_law ent_cont.continuousOn,third_law ent_cont.continuousOn,ent_square]
  norm_num

def squares (p : Plane) := p.1^2+p.2^2+part p^2
def pairs (p : Plane) := p.1*p.2+p.1*part p+p.2*part p

lemma squares_cont : Continuous squares := by unfold squares part; fun_prop
lemma pairs_cont : Continuous pairs := by unfold pairs part; fun_prop

lemma squares_moment : (∫ p, squares p ∂dir) = 3/5 := by
  have h₁ := dir_int (f := fun p => p.1^2) (by fun_prop)
  have h₂ := dir_int (f := fun p => p.2^2) (by fun_prop)
  have h₃ := dir_int (f := fun p => part p^2) (by unfold part; fun_prop)
  have hh : ContinuousOn (fun x : ℝ => x^2) (Icc 0 1) := by fun_prop
  unfold squares
  rw [integral_add (show Integrable (fun p : Plane => p.1^2+p.2^2) dir from h₁.add h₂) h₃,integral_add h₁ h₂,first_law hh,second_law hh,third_law hh,
    ← integral_unit]
  simp_rw [← pow_mul,integral_pow]
  norm_num

lemma pairs_moment : (∫ p, pairs p ∂dir) = 1/5 := by
  have he : pairs = fun p => (1-squares p)/2 := by
    ext1 p
    unfold pairs squares part
    ring
  rw [he,integral_div,integral_sub (integrable_const _)
    (dir_int squares_cont.continuousOn),squares_moment]
  norm_num

end Arc
end DelayedHopf
