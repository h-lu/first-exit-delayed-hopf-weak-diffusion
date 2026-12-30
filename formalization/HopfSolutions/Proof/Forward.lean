module

public import HopfSolutions.Proof.Dissipative

/-! Consistent positive-time solutions with continuous dependence on initial values. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

open scoped NNReal

namespace Flow


open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {f : E → E} {x y : E} {T : ℝ} {p q : ℝ → E}

omit [ProperSpace E] in
lemma bounded_dist {l r : ℝ} {K : ℝ≥0} {S : Set E} (hK : LipschitzOnWith K f S)
    (hp : ∀ t ∈ Icc l r, HasDerivAt p (f (p t)) t)
    (hq : ∀ t ∈ Icc l r, HasDerivAt q (f (q t)) t)
    (hp' : ∀ t ∈ Icc l r, p t ∈ S) (hq' : ∀ t ∈ Icc l r, q t ∈ S) (h : l ≤ r) :
    dist (p r) (q r) ≤ dist (p l) (q l) * Real.exp (K * (r-l)) :=
  dist_le_of_trajectories_ODE_of_mem (v := fun _ => f) (s := fun _ => S)
    (fun _ _ => hK)
    (fun _ ht => (hp _ ht).continuousAt.continuousWithinAt)
    (fun _ ht => (hp _ (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => hp' t (Ico_subset_Icc_self ht))
    (fun _ ht => (hq _ ht).continuousAt.continuousWithinAt)
    (fun _ ht => (hq _ (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => hq' t (Ico_subset_Icc_self ht))
    le_rfl r ⟨h,le_rfl⟩

lemma Segment.unique (hf : ContDiff ℝ 1 f) (hi : Inward f) (hp : Segment f x T p)
    (hq : Segment f x T q) (ht : 0 ≤ T) : p T = q T := by
  obtain ⟨K,hK⟩ := lip_ball hf ‖x‖
  have he := bounded_dist hK hp.2 hq.2
    (fun t h => by rw [mem_closedBall,dist_zero_right]; exact hp.bound hi h)
    (fun t h => by rw [mem_closedBall,dist_zero_right]; exact hq.bound hi h) ht
  simpa [hp.1,hq.1] using he

def path (hf : ContDiff ℝ 1 f) (hi : Inward f) (x : E) (t : ℝ) : E :=
  (segment_exists hf hi x t).choose t

variable (hf : ContDiff ℝ 1 f) (hi : Inward f)

lemma path_eq (hp : Segment f x T p) {t : ℝ} (ht : t ∈ Icc 0 T) :
    path hf hi x t = p t :=
  Segment.unique (p := (segment_exists hf hi x t).choose) hf hi (segment_exists hf hi x t).choose_spec (hp.restrict ht.2) ht.1

lemma path_zero (x : E) : path hf hi x 0 = x := (segment_exists hf hi x 0).choose_spec.1

lemma path_le (x : E) {t : ℝ} (ht : 0 ≤ t) : ‖path hf hi x t‖ ≤ ‖x‖ :=
  hi _ _ (segment_exists hf hi x t).choose (segment_exists hf hi x t).choose_spec ht

lemma path_deriv (x : E) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (path hf hi x) (f (path hf hi x t)) t := by
  obtain ⟨p,hp⟩ := segment_exists hf hi x (t+1)
  have he : t ∈ Icc 0 (t+1) := ⟨ht.le,by linarith⟩
  rw [path_eq hf hi hp he]
  exact (hp.2 t he).congr_of_eventuallyEq
    (Eventually.mono (Icc_mem_nhds ht (by linarith : t < t+1) : ∀ᶠ s in 𝓝 t, s ∈ Icc 0 (t+1))
      (fun _ h => path_eq hf hi hp h))

lemma path_tendsto (x : E) : Tendsto (path hf hi x) (𝓝[>] 0) (𝓝 x) := by
  obtain ⟨p,hp⟩ := segment_exists hf hi x 1
  have ht : Tendsto p (𝓝[>] 0) (𝓝 x) := by
    simpa only [hp.1] using
      ((hp.2 0 ⟨le_rfl,zero_le_one⟩).continuousAt.tendsto.mono_left
        (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
  apply ht.congr'
  filter_upwards [eventually_mem_nhdsWithin (s := Ioi (0:ℝ)),
    (show ∀ᶠ s in 𝓝[>] (0:ℝ), s ≤ 1 from
      (ge_mem_nhds zero_lt_one : ∀ᶠ s in 𝓝 (0:ℝ), s ≤ 1).filter_mono nhdsWithin_le_nhds)]
    with s hs hu
  exact (path_eq hf hi hp (t := s) ⟨le_of_lt hs,hu⟩).symm

lemma path_continuous {t : ℝ} (ht : 0 ≤ t) : Continuous (fun x => path hf hi x t) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let b := ‖x‖ + 1
  have hb : ‖x‖ < b := lt_add_of_pos_right _ zero_lt_one
  obtain ⟨K,hK⟩ := lip_ball hf b
  have hx : ∀ᶠ y in 𝓝 x, ‖y‖ < b := continuous_norm.continuousAt.eventually (gt_mem_nhds hb)
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (g := fun y => dist y x * Real.exp (K*(t-0)))
    (Eventually.of_forall fun _ => dist_nonneg)
  · filter_upwards [hx] with y hy
    obtain ⟨p,hp⟩ := segment_exists hf hi y t
    obtain ⟨q,hq⟩ := segment_exists hf hi x t
    rw [path_eq hf hi hp ⟨ht,le_rfl⟩,path_eq hf hi hq ⟨ht,le_rfl⟩]
    have hdist := bounded_dist hK hp.2 hq.2
      (fun s hs => by rw [mem_closedBall,dist_zero_right]; exact (hp.bound hi hs).trans hy.le)
      (fun s hs => by rw [mem_closedBall,dist_zero_right]; exact (hq.bound hi hs).trans hb.le) ht
    simpa only [hp.1,hq.1] using hdist
  · simpa using ((tendsto_id : Tendsto (fun y => y) (𝓝 x) (𝓝 x)).dist (tendsto_const_nhds (x := x))).mul_const
      (Real.exp (K*(t-0)))

end Flow
end DelayedHopf
