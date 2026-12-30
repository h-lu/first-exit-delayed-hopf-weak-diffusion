module

public import HopfSolutions.Proof.ArcMean
import Mathlib.Tactic.Module

/-! The odd Picard map preserves both uniform bounds, including the difference bounds. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


variable {w z : ℂ} {u : State} {r : ℝ}

def step (w : ℂ) (u : State) : State := fun i z =>
  P (mean w u i z) + channel w i • (z • Q (mean w u i z - u i z))

lemma P_P (a : Modes) : P (P a) = P a := by
  apply ext; intro n; simp only [P_apply]; split <;> rfl
lemma P_Q (a : Modes) : P (Q a) = 0 := by
  apply ext; intro n; rw [P_apply,Q_apply,invWeight,zero_apply]
  split_ifs <;> first | omega | simp
lemma high_P (a : Modes) : high (P a) = 0 := by
  apply ext; intro n; rw [high_apply,P_apply,zero_apply]
  split_ifs <;> first | omega | rfl
lemma high_Q (a : Modes) : high (Q a) = Q a := by
  apply ext; intro n; rw [high_apply,Q_apply,invWeight]
  split <;> simp
lemma Q_high (a : Modes) : Q (high a) = Q a := by
  apply ext; intro n; rw [Q_apply,high_apply,Q_apply,invWeight]
  split <;> simp

lemma step_P (w : ℂ) (u : State) (i : Side) (z : ℂ) : P (step w u i z) = P (mean w u i z) := by
  simp only [step,map_add,map_smul,P_P,P_Q,smul_zero,add_zero]

lemma step_high (w : ℂ) (u : State) (i : Side) (z : ℂ) :
    high (step w u i z) = channel w i • (z • Q (mean w u i z - u i z)) := by
  simp only [step,map_add,map_smul,high_P,high_Q,zero_add]

lemma low_eq (h : Ball w u) (i : Side) (hz : z ∈ disk) :
    P (residual w (step w u) i z) = P (error w u i z) := by
  rw [residual,map_sub,step_P,mean_eq h i hz,start,map_add,map_add,map_smul,
    base_P,first_P,map_add,map_smul,P_e]
  abel

def excess (w : ℂ) (u : State) (i : Side) (z : ℂ) :=
  z • high (first w i - slope w i) + (high (error w u i z) - high (residual w u i z))

lemma high_eq (h : Ball w u) (i : Side) (hz : z ∈ disk) :
    high (residual w (step w u) i z) = channel w i • (z • Q (excess w u i z)) := by
  rw [residual,map_sub,step_high,mean_eq h i hz,start,map_add,map_smul,high_e,slope_high]
  simp only [excess,map_add,map_sub,map_smul,Q_high,base_eq,Q_e,Q_e₃,third,residual,start]
  module

lemma excess_rate (h : Ball w u) (hw : w ∈ zone) (i : Side) (hr : Small r) :
    Rate r (excess w u i) (0.159*r) 0.218 := by
  have ht := (Rate.constant _ r).mono (first_error hw i) le_rfl
  apply (((Rate.id r).smul ht hr.1).add ((error_high h hw i hr).sub (h.high i r hr))).mono
  · nlinarith only [hr.1,mul_le_mul_of_nonneg_right hr.2.le hr.1]
  linarith only [hr.2]

lemma Ball.step (h : Ball w u) (hw : w ∈ zone) : Ball w (Arc.step w u) := by
  refine ⟨fun i z hz => ?_,fun i r hr =>
    (error_low h hw i hr).congr (fun _ hz => low_eq h i (hr.in_disk hz)),fun i r hr => ?_⟩
  · have hs := mean_shape h i hz
    exact hs.P.add ((((hs.sub (h.shape _ _ hz)).Q).scale _).scale _)
  have hv := (excess_rate h hw i hr).map Q (by norm_num : (0:ℝ) ≤ 1/8)
    (diag_norm invWeight_bound)
  have ht := (((Rate.id r).smul hv hr.1).scale (channel w i))
  apply (ht.mono (a := 0.025*r^2) (b := 0.05*r) ?_ ?_).congr
  · exact fun _ hz => high_eq h i (hr.in_disk hz)
  · linarith only [mul_le_mul_of_nonneg_right (channel_bound hw i) (sq_nonneg r),sq_nonneg r]
  linarith only [mul_le_mul_of_nonneg_right (channel_bound hw i) hr.1,hr.1]

end Arc
end DelayedHopf
