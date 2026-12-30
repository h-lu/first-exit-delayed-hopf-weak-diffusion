module

public import HopfSolutions.Proof.EvenRestore
import Mathlib.Tactic.Module

/-! Linearity for all continuous representatives of the even equations. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace EvenFlow

open Arc


variable {w h k h' k' : ℂ} {L U V U' V' : Spectrum} {x : ℝ}

def combine (c d : ℂ) (U V : Spectrum) : Spectrum := fun t => c • U t + d • V t

lemma combine_cont (c d : ℂ) (hu : ContinuousOn U Below) (hv : ContinuousOn V Below) :
    ContinuousOn (combine c d U V) Below :=
  ((continuousOn_const (c := c)).smul hu).add ((continuousOn_const (c := d)).smul hv)

lemma convTime_lin (c d : ℂ) (hl : ContinuousOn L Span)
    (hu : ContinuousOn U Below) (hv : ContinuousOn V Below) (hx : x ∈ Below) :
    convTime L (combine c d U V) x = c • convTime L U x + d • convTime L V x := by
  have ha : IntervalIntegrable (fun v => c • mul (L (x-v)) (U v)) volume 0 x :=
    (convTime_int hl hu hx).smul c
  have hb : IntervalIntegrable (fun v => d • mul (L (x-v)) (V v)) volume 0 x :=
    (convTime_int hl hv hx).smul d
  simp only [convTime,combine,map_add,map_smul]
  rw [intervalIntegral.integral_add ha hb, intervalIntegral.integral_smul,
    intervalIntegral.integral_smul]

lemma rhs_lin (hw : w ∈ zone) (c d h k h' k' : ℂ) (i : Side)
    (hu : ContinuousOn U Below) (hv : ContinuousOn V Below)
    (hu' : ContinuousOn U' Below) (hv' : ContinuousOn V' Below) (hx : x ∈ Below) :
    rhs w (c*h+d*h') (c*k+d*k') i (combine c d U U') (combine c d V V') x =
      c • rhs w h k i U V x + d • rhs w h' k' i U' V' x := by
  have hc : ContinuousOn (common w) Span := physicalK_cont hw _ _
  rw [rhs,convTime_lin c d hc hu hu' hx,convTime_lin c d (cross_cont hw i) hv hv' hx,rhs,rhs]
  module

lemma System.lin (s : System w h k U V) (t : System w h' k' U' V')
    (hw : w ∈ zone) (c d : ℂ) :
    System w (c*h+d*h') (c*k+d*k') (combine c d U U') (combine c d V V') := by
  refine ⟨combine_cont c d s.u t.u,combine_cont c d s.v t.v,fun x hx n hn => ?_,
    fun x hx n hn => ?_,fun x hx n hn => ?_⟩
  · obtain ⟨ha,hb⟩ := s.parity x hx n hn
    obtain ⟨hc,hd⟩ := t.parity x hx n hn
    simp [combine,ha,hb,hc,hd]
  · rw [rhs_lin hw c d _ _ _ _ _ s.u s.v t.u t.v (Ioo_subset_Ico_self hx)]
    simp only [combine,Arc.add_apply,Arc.smul_apply]
    linear_combination c*s.plus x hx n hn + d*t.plus x hx n hn
  rw [rhs_lin hw c d _ _ _ _ _ s.v s.u t.v t.u (Ioo_subset_Ico_self hx)]
  simp only [combine,Arc.add_apply,Arc.smul_apply]
  linear_combination c*s.minus x hx n hn + d*t.minus x hx n hn

lemma System.diff (s : System w h k U V) (t : System w h k U' V')
    (hw : w ∈ zone) : System w 0 0 (U-U') (V-V') := by
  have he (A B) : combine 1 (-1) A B = A-B := by
    funext x
    simp [combine,sub_eq_add_neg]
  simpa only [he,one_mul,neg_mul,add_neg_cancel] using s.lin t hw 1 (-1)

end EvenFlow
end DelayedHopf
