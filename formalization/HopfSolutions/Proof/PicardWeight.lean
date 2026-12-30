module

public import HopfSolutions.Proof.ProductDiff

/-! A Bielecki weight for convergence at each fixed parameter on the entire complex sector. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Iteration


open Contour Cells
variable {a : Data} {b e η α ω l k : ℝ} {z : ℂ}

lemma slope_rate (ha : a.Valid) (hb : Apex a b) (hz : z ∈ wedge a b e)
    (hα : |α| ≤ ell a b) (ho : ω ≤ 1) : U a ω z - α*V ω z ≤ 2 := by
  have h₁ : |1-z.im| ≤ 1+a.q*(b+1) := by
    simpa only [abs_one,abs_neg] using
      (show |1-z.im| ≤ |(1:ℝ)|+a.q*(b+1) by
        rw [sub_eq_add_neg]
        exact (abs_add_le ..).trans (add_le_add le_rfl ((abs_neg _).le.trans
          (wedge_roof ha hb hz))))
  have h₂ := (neg_le_abs (α*(1-z.im))).trans ((abs_mul α (1-z.im)).le.trans
    (mul_le_mul hα h₁ (abs_nonneg _) (hb.left ha).le))
  have ht : α ≤ a.p := by linarith [hb.slope,ha.p_pos,le_abs_self α]
  unfold U V
  linarith only [hb.start,h₂,mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr ho),
    (wedge_time ha hb hz).2,hb.lt ha,ha.q_lt_one]

lemma slope_gain (ha : a.Valid) (hb : Apex a b) (hz : z ∈ wedge a b e)
    (hα : |α| ≤ ell a b) (ho : ω ≤ 1) (hl : 0 ≤ l) :
    G a ω z-G a ω (back z α l) ≤ 2*l := by
  have hm : 0 ≤ 1-α^2 := by nlinarith [sq_abs α,abs_nonneg α,hb.slope,ha.p_lt_one]
  rw [G,G,Ut,Vt]
  linarith only [mul_le_mul_of_nonneg_right (slope_rate ha hb hz hα ho) hl,
    mul_nonneg hm (sq_nonneg l)]

def timeWeight (a : Data) (η k : ℝ) (z : ℂ) :=
  Real.exp ((2+k)*(z.re+a.T)/eps η)
def timeMax (a : Data) (η k : ℝ) := Real.exp ((2+k)*(1+a.T)/eps η)

lemma timeWeight_pos (a : Data) (η k : ℝ) (z : ℂ) :
    0 < timeWeight a η k z := Real.exp_pos _

lemma time_range (ha : a.Valid) (hb : Apex a b) (hη : 0 < η) (hk : 0 < k)
    (hz : z ∈ wedge a b e) :
    1 ≤ timeWeight a η k z ∧ timeWeight a η k z ≤ timeMax a η k := by
  obtain ⟨ht,hu⟩ := wedge_time ha hb hz
  have hp := eps_pos hη
  unfold timeWeight timeMax
  refine ⟨Real.one_le_exp ?_,Real.exp_le_exp.mpr ?_⟩
  · have : 0 ≤ z.re+a.T := by linarith
    positivity
  · gcongr
    exact hu.trans ((hb.lt ha).trans ha.q_lt_one).le

lemma time_kernel (ha : a.Valid) (hb : Apex a b) (hη : 0 < η) (_hk : 0 < k)
    (hz : z ∈ wedge a b e) (hα : |α| ≤ ell a b) (ho : ω ≤ 1) (hl : 0 ≤ l) :
    weight a η ω z (back z α l) * timeWeight a η k (back z α l) ≤
      timeWeight a η k z * Real.exp (-l/(eps η/k)) := by
  rw [weight,timeWeight,timeWeight,← Real.exp_add,← Real.exp_add,Real.exp_le_exp,
    back_re,div_div_eq_mul_div,← add_div,← add_div]
  apply div_le_div_of_nonneg_right _ (eps_pos hη).le
  linarith only [slope_gain ha hb hz hα ho hl]

def Near (S : Set ℂ) (a : Data) (η k : ℝ) (w : ℤ → ℝ) (D : ℝ) (u v : Trace) :=
  ∀ z ∈ S, ∀ j, ‖u z j-v z j‖ ≤ D*timeWeight a η k z*w j

end Iteration
end DelayedHopf
