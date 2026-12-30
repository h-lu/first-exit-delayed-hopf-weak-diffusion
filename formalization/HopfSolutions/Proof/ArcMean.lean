module

public import HopfSolutions.Proof.ArcAverage
import Mathlib.Tactic.Module

/-! The mean cubic has the prescribed linear part and controlled remainders in both projections. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


variable {w z : ℂ} {u : State} {r : ℝ}

def mean (w : ℂ) (u : State) : State := fun i z => ∫ p, term w u i z p ∂dir
def error (w : ℂ) (u : State) : State := fun i z => ∫ p, err w u i z p ∂dir

lemma lead_int (w : ℂ) (i : Side) : (∫ p, lead w i p ∂dir) = first w i := by
  have he : Integrable (fun p => a3 w p • base) dir := by
    apply dir_int
    have := ent3_cont
    unfold a3
    fun_prop
  have h₁ : Integrable (fun p : Plane => (p.1:ℂ) • ls w i) dir := dir_int (by fun_prop)
  have h₂ : Integrable (fun p : Plane => (p.2:ℂ) • ls w i) dir := dir_int (by fun_prop)
  have h₃ : Integrable (fun p : Plane => (part p:ℂ) • ls w i.other) dir :=
    dir_int (by unfold part; fun_prop)
  have h₄ : Integrable (fun p : Plane => (p.1:ℂ) • ls w i + (p.2:ℂ) • ls w i) dir := h₁.add h₂
  unfold lead
  rw [integral_add he (show Integrable (localSlope w i) dir from h₄.add h₃)]
  unfold localSlope a3 first
  rw [integral_add h₄ h₃,integral_add h₁ h₂]
  simp only [integral_smul_const,integral_const_mul,integral_complex_ofReal,entropy_moment,
    first_moment,second_moment,third_moment,Complex.ofReal_neg,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_ofNat]
  module

lemma mean_eq (h : Ball w u) (i : Side) (hz : z ∈ disk) :
    mean w u i z = base + z • first w i + error w u i z := by
  have hu : Integrable (fun p => z • lead w i p) dir :=
    (dir_int (lead_cont w i).continuousOn).smul z
  have hv : Integrable (fun p => base + z • lead w i p) dir := (integrable_const _).add hu
  simp only [mean,term_eq,integral_add hv (err_int h i hz),integral_add (integrable_const _) hu,
    integral_smul,lead_int,error]
  simp

lemma mean_shape (h : Ball w u) (i : Side) (hz : z ∈ disk) : Shape 1 (mean w u i z) := by
  apply shape_int (dir_int (term_cont h.cont i hz))
  refine dir_mem.mono fun p hp => ?_
  obtain ⟨hx,hy,ht⟩ := coords hp
  have ha := h.shape i _ (disk_shrink hz hx)
  have hb := h.shape i _ (disk_shrink hz hy)
  have hc := h.shape i.other _ (disk_shrink hz ht)
  exact ((((ha.conv hb).conv hc).relabel (by decide : (1+1+1)%2 = (1:ℤ)%2)).scale _).scale _

lemma error_rate (h : Ball w u) (hw : w ∈ zone) (L : Test) (i : Side) (hr : Small r) :
    Rate r (fun z => L.T (error w u i z)) ((∫ p, errBound L p ∂dir)*r^2)
      ((∫ p, errBoundD L p ∂dir)*r) := by
  have hi (z : ℂ) (hz : ‖z‖ ≤ r) := err_int h i (hr.in_disk hz)
  have ht := Rate.average (μ := dir) (r := r) (f := fun z p => L.T (err w u i z p))
    (fun z hz => L.T.integrable_comp (hi z hz)) ((errBound_int L).mul_const (r^2))
    ((errBoundD_int L).mul_const r) (dir_mem.mono fun _ hp => err_rate h hw L i hp hr)
  rw [integral_mul_const,integral_mul_const] at ht
  exact ht.congr fun z hz => (L.T.integral_comp_comm (hi z hz)).symm

lemma error_low (h : Ball w u) (hw : w ∈ zone) (i : Side) (hr : Small r) :
    Rate r (fun z => P (error w u i z)) (0.0292*r^2) (0.0584*r) := by
  apply (error_rate h hw fundamental i hr).mono
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [errBound_eval]
    norm_num [fundamental,linConst]
  apply mul_le_mul_of_nonneg_right _ hr.1
  rw [errBoundD_eval]
  norm_num [fundamental,linConst]

lemma error_high (h : Ball w u) (hw : w ∈ zone) (i : Side) (hr : Small r) :
    Rate r (fun z => high (error w u i z)) (0.0313*r^2) (0.0653*r) := by
  apply (error_rate h hw tailTest i hr).mono
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [errBound_eval]
    norm_num [tailTest,linConst]
  apply mul_le_mul_of_nonneg_right _ hr.1
  rw [errBoundD_eval]
  norm_num [tailTest,linConst]

end Arc
end DelayedHopf
