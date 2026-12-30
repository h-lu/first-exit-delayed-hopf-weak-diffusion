module

public import HopfSolutions.Proof.EnclosureInputs

/-! Convolution errors controlled by the integrals on the actual history interval. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Enclosure

open Arc EvenFlow


def cost (c d : ℝ) (u : Modes) := c*‖u 0‖ + d*‖off u‖
def ec (h A B H : ℝ) := 0.028*h*A + (0.097*h/2)*(B+H)
def er (h A B H : ℝ) := 0.097*h*A + (0.028*h+0.097*h)*(B+H)

variable {x A B H c d h : ℝ} {w : ℂ} {U : Spectrum}

lemma cost_int (u : Trace U) (hx : x ∈ Span) (c d : ℝ) :
    IntervalIntegrable (fun t => cost c d (U t)) volume 0 x :=
  ((u.cen hx).const_mul c).add ((u.rest hx).const_mul d)

lemma cost_bound (u : Trace U) (hx : x ∈ Span) (C : Stock U x A B H)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (∫ t in (0:ℝ)..x, cost c d (U t)) ≤ c*A + d*(B+H) := by
  unfold cost
  rw [intervalIntegral.integral_add ((u.cen hx).const_mul c) ((u.rest hx).const_mul d),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left C.cen hc)
    (mul_le_mul_of_nonneg_left (C.rest u hx) hd)

lemma charge_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (u : Trace U) (hx : x ∈ Span) (C : Stock U x A B H)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hb : ∀ t ∈ Icc (0:ℝ) x, ‖f t‖ ≤ cost c d (U t)) :
    ‖∫ t in (0:ℝ)..x, f t‖ ≤ c*A + d*(B+H) :=
  (intervalIntegral.norm_integral_le_of_norm_le hx.1
    (Eventually.of_forall fun t ht => hb t (Ioc_subset_Icc_self ht)) (cost_int u hx c d)).trans
      (cost_bound u hx C hc hd)

def remn (w : ℂ) (i j : Side) (U : Spectrum) (x t : ℝ) :=
  mul (link false w i j x t - kernel0) (U t)

lemma remn_int (hw : w ∈ zone) (i j : Side) (u : Trace U) (hx : x ∈ Span) :
    IntervalIntegrable (remn w i j U x) volume 0 x := by
  unfold remn
  simp only [map_sub,_root_.sub_apply]
  exact (feed_int false hw i j u.good hx).sub (span_int (u.map (mul kernel0)) hx)

lemma history_remn (hw : w ∈ zone) (i j : Side) (u : Trace U) (hx : x ∈ Span) :
    history false w i j U x - mul kernel0 (∫ t in (0:ℝ)..x, U t) =
      ∫ t in (0:ℝ)..x, remn w i j U x t := by
  simp only [history,remn,map_sub,_root_.sub_apply]
  rw [← (mul kernel0).intervalIntegral_comp_comm (span_int u.int hx),
    ← intervalIntegral.integral_sub (feed_int false hw i j u.good hx)
      (span_int (u.map (mul kernel0)) hx)]
  rfl

lemma history_error (hw : w ∈ zone) (hw' : ‖w‖ = 1) (i j : Side) (u : Trace U)
    (hx : x ∈ Span) (hh : x ≤ h) (C : Stock U x A B H) :
    PairBound (history false w i j U x - mul kernel0 (∫ t in (0:ℝ)..x, U t))
      (ec h A B H) (er h A B H) := by
  rw [history_remn hw i j u hx]
  have hi := remn_int hw i j u hx
  have hp := hx.1.trans hh
  constructor
  · rw [← atMode_apply 0,← (atMode 0).intervalIntegral_comp_comm hi]
    unfold ec
    apply charge_bound u hx C (by positivity) (by positivity)
    intro t ht
    exact zero_conv (link_bound hw hw' i j hx ht hh) (u.shape t ⟨ht.1,ht.2.trans hx.2⟩).sym
  rw [← off.intervalIntegral_comp_comm hi]
  unfold er
  apply charge_bound u hx C (by positivity) (by positivity)
  intro t ht
  exact off_conv (link_bound hw hw' i j hx ht hh) _

end Enclosure
end DelayedHopf
