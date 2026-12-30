module

public import HopfSolutions.Proof.ArcPairRate

/-! Exponential factor in the two-input average and explicit integrated constants. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


variable {w : ℂ} {r t : ℝ}

def pairTerm (w : ℂ) (i j : Side) (z : ℂ) (t : ℝ) :=
  factor (a2 w t) z • prodHat w i j z t

def kernelHat (w : ℂ) (i j : Side) (z : ℂ) :=
  (1/3:ℂ) • ∫ t, pairTerm w i j z t ∂arcMeasure
def kernel0 := (1/3:ℂ) • mul e e

namespace KTest

def valB (L : KTest) (t : ℝ) := 1.011*L.dev 1.0001 t + 1.011*0.0103*2
def difB (L : KTest) (t : ℝ) :=
  1.011*0.0103*1.0001*L.dev 1.0001 t + 1.011*L.devD 1.0001 t + 1.011*0.0103*2

lemma rem_nn (L : KTest) : 0 ≤ L.rem := by have := L.ha; unfold rem; positivity

lemma dev_nn (L : KTest) (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ L.dev 1.0001 t := by
  have := L.ha
  have := L.hk
  have := L.rem_nn
  have := ht.1
  have := (reflect_time ht).1
  unfold dev lin
  positivity

lemma pair_rate (L : KTest) (hw : w ∈ zone) (i j : Side)
    (ht : t ∈ Icc (0:ℝ) 1) (hr : Small r) :
    Rate r (fun z => L.T (pairTerm w i j z t - mul e e))
      (L.valB t*r) (L.difB t) := by
  have h₁ := L.rem_nn
  have h₂ := L.hk
  have h₃ := ht.1
  have h₄ := (reflect_time ht).1
  have h₅ := hr.1
  have hp := (L.prod hw i j hr ht).mono (a := L.dev 1.0001 t*r) (b := L.devD 1.0001 t)
    (by unfold dev; gcongr <;> exact hr.2.le)
    (by unfold devD; gcongr <;> exact hr.2.le)
  have ha := a2_bound hw ht
  have he := (rate_factor hr ha exp2).smul hp hr.1
  have hd := (rate_drift hr ha exp2).smul ((Rate.constant _ r).mono L.on_base le_rfl) hr.1
  apply ((he.add hd).mono (a := L.valB t*r) (b := L.difB t) ?_ ?_).congr
  · intro z _
    simp only [pairTerm,drift,map_sub,map_smul,sub_smul,one_smul,smul_sub]
    abel
  · exact le_of_eq (by unfold valB; ring)
  unfold difB
  linarith only [mul_le_mul_of_nonneg_left hr.2.le (L.dev_nn ht)]

lemma valB_int (L : KTest) : Integrable L.valB arcMeasure := by
  apply arc_int; unfold valB dev; fun_prop
lemma difB_int (L : KTest) : Integrable L.difB arcMeasure := by
  apply arc_int; unfold difB dev devD; fun_prop

def value (L : KTest) := L.lin+(L.rem*1.0001*(3/4)+L.k*0.152^2*1.0001*(1/8))
def diff (L : KTest) := L.lin+(2*L.rem*1.0001*(3/4)+2*L.k*0.152*0.206*1.0001*(1/8))

lemma two_moments (a b c : ℝ) :
    (∫ t, a+(b*(t^2+(1-t)^2)+c*(t*(1-t))) ∂arcMeasure) = a+(b*(3/4)+c*(1/8)) := by
  have hi := (arc_int (g := fun t => t^2+(1-t)^2) (by fun_prop)).const_mul b
  have hj := (arc_int (g := fun t => t*(1-t)) (by fun_prop)).const_mul c
  rw [integral_add (integrable_const _) (show Integrable
    (fun t => b*(t^2+(1-t)^2)+c*(t*(1-t))) arcMeasure from hi.add hj),
    integral_add hi hj,integral_const_mul,integral_const_mul,arc_squares,arc_cross]
  simp

lemma valB_eval (L : KTest) :
    (∫ t, L.valB t ∂arcMeasure) = 1.011*L.value+1.011*0.0103*2 := by
  have hi := (arc_int (g := L.dev 1.0001) (by unfold dev; fun_prop)).const_mul 1.011
  unfold valB
  rw [integral_add hi (integrable_const _),integral_const_mul]
  unfold dev value
  rw [two_moments]
  simp

lemma difB_eval (L : KTest) :
    (∫ t, L.difB t ∂arcMeasure) =
      1.011*0.0103*1.0001*L.value+1.011*L.diff+1.011*0.0103*2 := by
  have hi := (arc_int (g := L.dev 1.0001) (by unfold dev; fun_prop)).const_mul (1.011*0.0103*1.0001)
  have hj := (arc_int (g := L.devD 1.0001) (by unfold devD; fun_prop)).const_mul 1.011
  unfold difB
  rw [integral_add (show Integrable (fun t => _ * L.dev 1.0001 t + _ * L.devD 1.0001 t)
    arcMeasure from hi.add hj) (integrable_const _),integral_add hi hj,integral_const_mul,
    integral_const_mul]
  unfold dev devD value diff
  rw [two_moments,two_moments]
  simp

end KTest

end Arc
end DelayedHopf
