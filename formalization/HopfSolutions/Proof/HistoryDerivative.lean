module

public import HopfSolutions.Proof.HistorySwap

/-! Differentiation of a Volterra history. The diagonal contribution is the constant kernel. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace EvenFlow

open Arc


variable {w : ℂ} {x b v : ℝ} {U : Spectrum}

lemma initial_seg (hb : b ∈ Below) : Icc (0:ℝ) b ⊆ Below :=
  fun _ hx => ⟨hx.1,hx.2.trans_lt hb.2⟩

lemma below_int {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : ContinuousOn f Below) (hb : b ∈ Below) : IntervalIntegrable f volume 0 b :=
  (hf.mono (initial_seg hb)).intervalIntegrable_of_Icc hb.1

lemma below_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hf : ContinuousOn f Below) (hx : x ∈ Interior) :
    HasDerivAt (fun y => ∫ t in (0:ℝ)..y, f t) (f x) x := by
  have hc := hf.mono Ioo_subset_Ico_self
  exact intervalIntegral.integral_hasDerivAt_right (below_int hf (Ioo_subset_Ico_self hx))
    (hc.stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (hc.continuousAt (isOpen_Ioo.mem_nhds hx))

lemma feed_region (hw : w ∈ zone) (i j : Side) (h : Input U) (hb : b ∈ Below) :
    ContinuousOn (Function.uncurry (feed true w i j U)) (region b) := by
  have hx (p : ℝ × ℝ) (hp : p ∈ region b) : p.1 ∈ Interior :=
    ⟨hp.1.trans hp.2.1,hp.2.2.trans hb.2⟩
  have ht := modK_cont (S := region b) (a := Prod.fst) (b := Prod.snd)
    (c := fun p => p.2/p.1) true hw i j continuous_fst.continuousOn continuous_snd.continuousOn
    (continuous_snd.continuousOn.div continuous_fst.continuousOn
      (fun _ hp => (hx _ hp).1.ne'))
    (fun _ hp => sub_mem (Ioo_subset_Icc_self (hx _ hp)) ⟨hp.1.le,hp.2.1.le⟩)
    (fun _ hp => (div_lt_one (hx _ hp).1).mpr hp.2.1)
  exact continuous_mul.comp_continuousOn (ht.prodMk (h.cont.comp continuous_snd.continuousOn
    (fun _ hp => ⟨hp.1.le,hp.2.1.trans (hx _ hp).2⟩)))

lemma feed_time_cont (hw : w ∈ zone) (i j : Side) (U : Spectrum)
    (hv : v ∈ Ioo 0 b) (hb : b ∈ Below) :
    ContinuousOn (fun x => feed false w i j U x v) (Icc v b) := by
  have hj := (J_cont w).comp_continuousOn
    ((continuousOn_id (s := Icc v b)).prodMk (continuousOn_const (c := v)))
  have hk := (K_cont hw i j).comp ((continuousOn_id (s := Icc v b)).sub
    (continuousOn_const (c := v))) (fun _ hx =>
      sub_mem ⟨hv.1.le.trans hx.1,hx.2.trans hb.2.le⟩ ⟨hv.1.le,hx.1⟩)
  exact continuous_mul.comp_continuousOn ((hj.smul hk).prodMk (continuousOn_const (c := U v)))

lemma feed_deriv (hw : w ∈ zone) (i j : Side) (U : Spectrum)
    (hx : x ∈ Ioc (0:ℝ) 1) (hv : v ∈ Ico (0:ℝ) x) :
    HasDerivAt (fun y => feed false w i j U y v) (feed true w i j U x v) x :=
  ((mul.flip (U v)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x (link_deriv hw i j hx hv)

lemma history_primitive (hw : w ∈ zone) (i j : Side) (h : Input U) (hb : b ∈ Below) :
    history false w i j U b =
      (∫ v in (0:ℝ)..b, mul kernel0 (U v)) + (∫ x in (0:ℝ)..b, history true w i j U x) := by
  obtain ⟨B,hB,hu⟩ := h.growth
  have he := triangle_ftc (F := feed false w i j U) (B := 8*B) hb.1 (feed_region hw i j h hb)
    (fun _ hx => feed_int true hw i j h (Ico_subset_Icc_self
      (initial_seg hb (Ioo_subset_Icc_self hx))))
    (fun _ hx => feed_norm_integral true hw i j (Ico_subset_Icc_self
      (initial_seg hb (Ioo_subset_Icc_self hx))) hB
      (fun _ hv => hu _ ⟨hv.1.le,hv.2.trans (hx.2.trans hb.2)⟩))
    (fun _ hv => feed_time_cont hw i j U hv hb)
    (fun _ hv _ hx => feed_deriv hw i j U ⟨hv.1.trans hx.1,(hx.2.trans hb.2).le⟩
      ⟨hv.1.le,hx.1⟩)
  have hd : (fun v => feed false w i j U v v) = (fun v => mul kernel0 (U v)) := by
    funext v; rw [feed,link_diag hw]
  have hc := (mul kernel0).continuous.comp_continuousOn h.cont
  change (∫ x in (0:ℝ)..b, history true w i j U x) = _ at he
  rw [he,intervalIntegral.integral_sub (feed_int false hw i j h (Ico_subset_Icc_self hb))
      (show IntervalIntegrable (fun v => feed false w i j U v v) volume 0 b by
        rw [hd]; exact below_int hc hb),hd]
  exact (add_sub_cancel _ _).symm

lemma history_deriv (hw : w ∈ zone) (i j : Side) (h : Input U) (hx : x ∈ Interior) :
    HasDerivAt (history false w i j U)
      (mul kernel0 (U x) + history true w i j U x) x := by
  have hu : ContinuousOn (fun v => mul kernel0 (U v)) Below :=
    (mul kernel0).continuous.comp_continuousOn h.cont
  have hv := (history_cont true hw i j h).mono Ico_subset_Icc_self
  apply ((below_deriv hu hx).add (below_deriv hv hx)).congr_of_eventuallyEq
  exact (isOpen_Ioo.eventually_mem hx).mono fun _ hy =>
    history_primitive hw i j h (Ioo_subset_Ico_self hy)

end EvenFlow
end DelayedHopf
