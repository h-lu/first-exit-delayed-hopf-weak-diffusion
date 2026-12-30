module

public import HopfSolutions.Proof.ArcBounds

/-! Passage from pointwise bounds to averaged spectra. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


variable {w z : ℂ} {u : State} {r m d : ℝ} {E : Type} [NormedAddCommGroup E]

lemma Rate.cont {f : ℂ → E} (h : Rate r f m d) (hz : ‖z‖ < r) : ContinuousAt f z := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hh : Tendsto (fun t : ℂ => d*‖t-z‖) (𝓝 z) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℂ => d*‖t-z‖) by fun_prop).tendsto z
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall (fun x => norm_nonneg _)) ?_
  exact (continuous_norm.continuousAt.eventually_lt continuousAt_const hz).mono fun t ht =>
    h.diff _ ht.le _ hz.le

lemma Ball.cont (h : Ball w u) (i : Side) : ContinuousOn (u i) disk := by
  intro z hz
  obtain ⟨r,hl,hr⟩ := exists_between (show ‖z‖ < 1.0001 from hz)
  have hb := h.rest i (r := r) ⟨(norm_nonneg _).trans hl.le,hr⟩
  have hs : Continuous (fun z : ℂ => start w z i) := by unfold start; fun_prop
  have he : u i = residual w u i + (fun z => start w z i) := by
    funext y; rw [Pi.add_apply,residual,sub_add_cancel]
  rw [he]
  exact ((hb.cont hl).add hs.continuousAt).continuousWithinAt

lemma Rate.average {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedSpace ℝ E] {f : ℂ → X → E} {a b : X → ℝ}
    (hi : ∀ z, ‖z‖ ≤ r → Integrable (f z) μ)
    (ha : Integrable a μ) (hb : Integrable b μ)
    (hf : ∀ᵐ x ∂μ, Rate r (fun z => f z x) (a x) (b x)) :
    Rate r (fun z => ∫ x, f z x ∂μ) (∫ x, a x ∂μ) (∫ x, b x ∂μ) := by
  refine ⟨fun z hz => norm_integral_le_of_norm_le ha (hf.mono (fun x hx => hx.val z hz)),
    fun z hz v hv => ?_⟩
  rw [← integral_sub (hi z hz) (hi v hv),← integral_mul_const]
  exact norm_integral_le_of_norm_le (hb.mul_const _) (hf.mono (fun _ hx => hx.diff z hz v hv))

lemma term_cont (h : ∀ i, ContinuousOn (u i) disk) (i : Side) (hz : z ∈ disk) :
    ContinuousOn (term w u i z) triangle := by
  have a : ContinuousOn (fun p : Plane => u i (p.1*z)) triangle :=
    (h i).comp (by fun_prop) (fun _ hp => disk_shrink hz (coords hp).1)
  have b : ContinuousOn (fun p : Plane => u i (p.2*z)) triangle :=
    (h i).comp (by fun_prop) (fun _ hp => disk_shrink hz (coords hp).2.1)
  have c : ContinuousOn (fun p : Plane => u i.other (part p*z)) triangle :=
    (h i.other).comp (by unfold part; fun_prop) (fun _ hp => disk_shrink hz (coords hp).2.2)
  have hf : Continuous (fun p => factor (a3 w p) z) :=
    ((continuous_const.mul (Complex.continuous_ofReal.comp ent3_cont)).mul continuous_const).cexp
  exact hf.continuousOn.smul ((continuousOn_const (c := (1/3:ℂ))).smul
    ((mul.continuous.comp_continuousOn ((mul.continuous.comp_continuousOn a).clm_apply b)).clm_apply c))

lemma lead_cont (w : ℂ) (i : Side) : Continuous (lead w i) := by
  have he := ent3_cont
  unfold lead a3 localSlope part
  fun_prop

lemma err_int (h : Ball w u) (i : Side) (hz : z ∈ disk) :
    Integrable (err w u i z) dir := by
  have he : err w u i z = fun p => term w u i z p - (base + z • lead w i p) := by
    funext p
    rw [term_eq,add_sub_cancel_left]
  rw [he]
  exact (dir_int (term_cont h.cont i hz)).sub
    (dir_int ((continuous_const (y := base)).add ((continuous_const (y := z)).smul (lead_cont w i))).continuousOn)

end Arc
end DelayedHopf
