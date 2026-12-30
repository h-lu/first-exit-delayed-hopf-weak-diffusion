module

public import HopfSolutions.Proof.EvenHistory

/-! Continuity through the endpoint, holomorphic parameter dependence, and bounds for both histories. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace EvenFlow

open Arc


variable {w : ℂ} {x B : ℝ} {U : Spectrum}

lemma scaled_int (d : Bool) (hw : w ∈ zone) (i j : Side) (h : Input U) (hx : x ∈ Span) :
    Integrable (scaled d w i j U x) unit := by
  obtain ⟨B,hB,hb⟩ := h.growth
  exact (envelope_int.const_mul (2*B)).mono'
    ((scaled_cont d hw i j h.cont hx).aestronglyMeasurable measurableSet_Ioo)
    (unit_mem.mono fun t ht => scaled_bound d hw i j hx ht hB (hb _ (prod_lt hx ht)))

lemma feed_int (d : Bool) (hw : w ∈ zone) (i j : Side) (h : Input U) (hx : x ∈ Span) :
    IntervalIntegrable (feed d w i j U x) volume 0 x :=
  scale_int x _ _ (fun hx => scaled_eq hx d w i j U) (scaled_int d hw i j h hx)

lemma history_cont (d : Bool) (hw : w ∈ zone) (i j : Side) (h : Input U) :
    ContinuousOn (history d w i j U) Span := by
  obtain ⟨B,hB,hb⟩ := h.growth
  rw [funext (history_eq d w i j U)]
  exact continuousOn_id.smul (continuousOn_of_dominated (F := scaled d w i j U)
    (fun _ hx => (scaled_int d hw i j h hx).aestronglyMeasurable)
    (fun x hx => unit_mem.mono fun t ht => scaled_bound d hw i j hx ht hB (hb _ (prod_lt hx ht)))
    (envelope_int.const_mul (2*B)) (unit_mem.mono fun _ ht => scaled_time d hw i j h.cont ht))

lemma history_param {V : ℂ → Spectrum} (d : Bool) (i j : Side) (hx : x ∈ Span)
    (hc : ∀ w ∈ zone, ContinuousOn (V w) Below)
    (hp : ∀ y ∈ Below, DifferentiableOn ℂ (fun w => V w y) zone)
    (hB : 0 ≤ B) (hb : ∀ w ∈ zone, Bound (V w) B) :
    DifferentiableOn ℂ (fun w => history d w i j (V w) x) zone := by
  simp_rw [history_eq]
  have hi (w : ℂ) (hw : w ∈ zone) :=
    scaled_int d hw i j ⟨hc w hw, B,hB,hb w hw⟩ hx
  have ha := diff_average zone_open hi (envelope_int.const_mul (2*B))
    (unit_mem.mono fun t ht => diff_mul (modK_param d i j t hx
      (prod_mem hx (Ioo_subset_Icc_self ht))) (hp _ (prod_lt hx ht)))
    (unit_mem.mono fun t ht w hw => scaled_bound d hw i j hx ht hB (hb _ hw _ (prod_lt hx ht)))
  exact ha.const_smul x

lemma feed_norm_integral (d : Bool) (hw : w ∈ zone) (i j : Side) (hx : x ∈ Span)
    (hB : 0 ≤ B) (hb : ∀ v ∈ Ioo (0:ℝ) x, ‖U v‖ ≤ B*fWeight v) :
    (∫ v in (0:ℝ)..x, ‖feed d w i j U x v‖) ≤ 8*B := by
  rcases eq_or_lt_of_le hx.1 with rfl|hx'
  · simp [hB]
  have hs (t) (ht : t ∈ Interior) := scaled_bound d hw i j hx ht hB
    (hb (x*t) ⟨mul_pos hx' ht.1,mul_lt_of_lt_one_right hx' ht.2⟩)
  rw [scale_integral x _ (fun t => ‖scaled d w i j U x t‖) (fun hn t => by
    rw [scaled_eq hn]),smul_eq_mul]
  have he := norm_integral_le_of_norm_le (envelope_int.const_mul (2*B))
    (unit_mem.mono fun t ht => (show ‖‖scaled d w i j U x t‖‖ ≤ _ by
      rw [norm_norm]; exact hs t ht))
  rw [integral_const_mul,envelope_integral] at he
  apply (mul_le_mul_of_nonneg_left ((le_abs_self _).trans he) hx.1).trans
  linarith only [mul_le_mul_of_nonneg_right hx.2 hB,hB]

lemma history_bound (d : Bool) (hw : w ∈ zone) (i j : Side) (hx : x ∈ Span)
    (hB : 0 ≤ B) (hb : ∀ v ∈ Ioo (0:ℝ) x, ‖U v‖ ≤ B*fWeight v) :
    ‖history d w i j U x‖ ≤ 8*B :=
  (intervalIntegral.norm_integral_le_integral_norm hx.1).trans
    (feed_norm_integral d hw i j hx hB hb)

end EvenFlow
end DelayedHopf
