module

public import HopfSolutions.Proof.EvenWeight

/-! The primitive for the rescaled zero component, including its terminal value. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace EvenFlow

open Arc


variable {x B : ℝ} {a b : ℝ → ℂ}

def integrate (a : ℝ → ℂ) (x : ℝ) := ∫ t in (0:ℝ)..x, gWeight t • a t

lemma integrate_on (ha : ContinuousOn a Span) :
    IntegrableOn (fun t => gWeight t • a t) Span :=
  gWeight_on.smul_continuousOn ha isCompact_Icc

lemma integrate_cont (ha : ContinuousOn a Span) : ContinuousOn (integrate a) Span := by
  have hi := integrate_on ha
  rw [show Span = uIcc (0:ℝ) 1 from (uIcc_of_le zero_le_one).symm] at hi ⊢
  exact intervalIntegral.continuousOn_primitive_interval hi

lemma integrate_deriv (ha : ContinuousOn a Span) (hx : x ∈ Interior) :
    HasDerivAt (integrate a) (gWeight x • a x) x := by
  have hc : ContinuousOn gWeight Below :=
    fun _ hy => (gWeight_cont hy.2).continuousWithinAt
  exact below_deriv (hc.smul (ha.mono Ico_subset_Icc_self)) hx

lemma integrate_param {f : ℂ → ℝ → ℂ} (hx : x ∈ Span)
    (hc : ∀ w ∈ zone, ContinuousOn (f w) Span)
    (hd : ∀ t ∈ Span, DifferentiableOn ℂ (fun w => f w t) zone)
    (hn : ∀ w ∈ zone, ∀ t ∈ Span, ‖f w t‖ ≤ B) :
    DifferentiableOn ℂ (fun w => integrate (f w) x) zone := by
  have hs : Ioo 0 x ⊆ Span := fun _ ht => ⟨ht.1.le,ht.2.le.trans hx.2⟩
  simp only [integrate,integral_open hx.1]
  apply diff_average (f := fun w t => gWeight t • f w t) zone_open
    (fun _ hw => (integrate_on (hc _ hw)).mono_set hs)
    (Integrable.mul_const (gWeight_on.mono_set hs) B)
  · exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht => (hd t (hs ht)).const_smul (gWeight t)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht w hw
  rw [norm_smul,Real.norm_of_nonneg (gWeight_nn (hs ht).2)]
  exact mul_le_mul_of_nonneg_left (hn w hw t (hs ht)) (gWeight_nn (hs ht).2)

lemma integrate_zero (a : ℝ → ℂ) : integrate a 0 = 0 := by simp [integrate]

lemma integrate_bound (hx : x ∈ Span) (hB : 0 ≤ B)
    (hh : ∀ t ∈ Span, ‖a t‖ ≤ B*W t) :
    ‖integrate a x‖ ≤ 0.001*B*W x := by
  apply integral_gain hx hB
  intro t ht
  have hs : t ∈ Span := ⟨ht.1.le,ht.2.le.trans hx.2⟩
  rw [norm_smul,Real.norm_of_nonneg (gWeight_nn hs.2)]
  exact (mul_le_mul_of_nonneg_left (hh t hs) (gWeight_nn hs.2)).trans_eq
    (by unfold kernelWeight; ring)

lemma integrate_sub (hx : x ∈ Span) (ha : ContinuousOn a Span) (hb : ContinuousOn b Span) :
    integrate a x - integrate b x = integrate (fun t => a t-b t) x := by
  simp only [integrate,smul_sub,intervalIntegral.integral_sub
    (span_int (integrate_on ha) hx) (span_int (integrate_on hb) hx)]

end EvenFlow
end DelayedHopf
