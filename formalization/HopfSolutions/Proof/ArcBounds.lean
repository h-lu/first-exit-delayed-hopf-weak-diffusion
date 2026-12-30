module

public import HopfSolutions.Proof.ArcQuadratic

/-! Majorants for the remainders of the two projections and their integral moments. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


variable {w : ℂ} {u : State} {p : Plane} {r : ℝ}

def errBound (L : Test) (p : Plane) :=
  1.02 * major L p + (1.02*0.0163*L.l + 1.02*0.0163^2*L.m)
def errBoundD (L : Test) (p : Plane) :=
  (1.02*0.0163*1.0001 * major L p + 1.02 * majorD L p) +
    (2*1.02*0.0163*L.l + 1.02*0.0163^2*L.m)

lemma major_nn (L : Test) (hp : p ∈ triangle) : 0 ≤ major L p := by
  have := L.ha
  have := L.hb
  have := squares_nn p
  have := pairs_nn hp
  unfold major linConst
  positivity

lemma err_rate (h : Ball w u) (hw : w ∈ zone) (L : Test) (i : Side)
    (hp : p ∈ triangle) (hr : Small r) :
    Rate r (fun z => L.T (err w u i z p)) (errBound L p*r^2) (errBoundD L p*r) := by
  have ha := a3_bound hw hp
  have h₁ := (rate_factor hr ha exp3).smul (rest3_rate h hw L i hp hr) hr.1
  have h₂ := (rate_drift hr ha exp3).smul ((Rate.id r).smul
    ((Rate.constant _ r).mono (L.on_slope hw i hp) le_rfl) hr.1) hr.1
  have h₃ := (rate_second hr ha exp3).smul ((Rate.constant _ r).mono L.on_base le_rfl) hr.1
  apply (((h₁.add h₂).add h₃).mono (a := errBound L p*r^2) (b := errBoundD L p*r) ?_ ?_).congr
  · intros
    simp only [err,map_add,map_smul]
  · exact le_of_eq (by unfold errBound; ring)
  unfold errBoundD
  linarith only [mul_le_mul_of_nonneg_left hr.2.le (mul_nonneg (major_nn L hp) hr.1)]

lemma major_cont (L : Test) : Continuous (major L) :=
  (((continuous_const.mul squares_cont).add (continuous_const.mul pairs_cont)).div_const _)
lemma majorD_cont (L : Test) : Continuous (majorD L) :=
  (((continuous_const.mul squares_cont).add (continuous_const.mul pairs_cont)).div_const _)

lemma errBound_int (L : Test) : Integrable (errBound L) dir :=
  dir_int ((continuous_const.mul (major_cont L)).add continuous_const).continuousOn
lemma errBoundD_int (L : Test) : Integrable (errBoundD L) dir :=
  dir_int (((continuous_const.mul (major_cont L)).add (continuous_const.mul
    (majorD_cont L))).add continuous_const).continuousOn

lemma major_int (L : Test) : (∫ p, major L p ∂dir) = linConst L/5+0.048/15 := by
  unfold major
  rw [integral_div,integral_add ((dir_int squares_cont.continuousOn).const_mul _)
    ((dir_int pairs_cont.continuousOn).const_mul _),integral_const_mul,integral_const_mul,
    squares_moment,pairs_moment]
  ring

lemma majorD_int (L : Test) : (∫ p, majorD L p ∂dir) = 2*linConst L/5+0.131/15 := by
  unfold majorD
  rw [integral_div,integral_add ((dir_int squares_cont.continuousOn).const_mul _)
    ((dir_int pairs_cont.continuousOn).const_mul _),integral_const_mul,integral_const_mul,
    squares_moment,pairs_moment]
  ring

lemma errBound_eval (L : Test) : (∫ p, errBound L p ∂dir) =
    1.02*(linConst L/5+0.048/15)+(1.02*0.0163*L.l+1.02*0.0163^2*L.m) := by
  unfold errBound
  rw [integral_add ((dir_int (major_cont L).continuousOn).const_mul _)
    (integrable_const _),integral_const_mul,major_int]
  simp

lemma errBoundD_eval (L : Test) : (∫ p, errBoundD L p ∂dir) =
    (1.02*0.0163*1.0001*(linConst L/5+0.048/15)+1.02*(2*linConst L/5+0.131/15))+
    (2*1.02*0.0163*L.l+1.02*0.0163^2*L.m) := by
  have h := (dir_int (major_cont L).continuousOn).const_mul (1.02*0.0163*1.0001)
  have k := (dir_int (majorD_cont L).continuousOn).const_mul 1.02
  unfold errBoundD
  rw [integral_add (show Integrable (fun p => _ * major L p + _ * majorD L p) dir from h.add k)
    (integrable_const _),integral_add h k,integral_const_mul,integral_const_mul,major_int,majorD_int]
  simp

end Arc
end DelayedHopf
