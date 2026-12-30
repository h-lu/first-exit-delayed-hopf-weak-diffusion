module

public import HopfSolutions.Proof.Forward

/-! Uniqueness at an initial endpoint where the data are given by a one-sided limit. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

open scoped NNReal

namespace Flow


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {f : E → E} {x : E} {T : ℝ} {p q : ℝ → E}

def From (f : E → E) (x : E) (p : ℝ → E) : Prop :=
  Tendsto p (𝓝[>] 0) (𝓝 x) ∧ ∀ t > (0:ℝ), HasDerivAt p (f (p t)) t

omit [ProperSpace E] in
lemma From.bound (hp : From f x p) (hi : Inward f) (ht : 0 < T) :
    ‖p T‖ ≤ ‖x‖ := by
  apply ge_of_tendsto hp.1.norm
  filter_upwards [eventually_mem_nhdsWithin, (ge_mem_nhds ht : ∀ᶠ s in 𝓝 (0:ℝ), s ≤ T).filter_mono
    (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)] with s hs hu
  have hs' : 0 < s := hs
  have hseg : Segment f (p s) (T-s) (fun t => p (s+t)) := by
    refine ⟨by simp,?_⟩
    intro t h
    exact (hp.2 _ (by linarith [h.1] : 0 < s+t)).comp_const_add s t
  simpa using hi _ _ _ hseg (sub_nonneg.mpr hu)

lemma From.unique (hf : ContDiff ℝ 1 f) (hi : Inward f) (hp : From f x p) (hq : From f x q)
    (ht : 0 < T) : p T = q T := by
  obtain ⟨K,hK⟩ := lip_ball hf ‖x‖
  have hlim : Tendsto (fun s => dist (p s) (q s) * Real.exp (K*(T-s))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hs : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (hp.1.dist hq.1).mul (((hs.const_sub T).const_mul (K:ℝ)).rexp)
  apply dist_le_zero.mp
  apply ge_of_tendsto hlim
  filter_upwards [eventually_mem_nhdsWithin,(ge_mem_nhds ht : ∀ᶠ s in 𝓝 (0:ℝ), s ≤ T).filter_mono
    (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)] with s hs hu
  have hs' : 0 < s := hs
  exact bounded_dist hK (fun _ h => hp.2 _ (hs'.trans_le h.1))
    (fun _ h => hq.2 _ (hs'.trans_le h.1))
    (fun _ h => by rw [Metric.mem_closedBall,dist_zero_right]; exact hp.bound hi (hs'.trans_le h.1))
    (fun _ h => by rw [Metric.mem_closedBall,dist_zero_right]; exact hq.bound hi (hs'.trans_le h.1)) hu

end Flow
end DelayedHopf
