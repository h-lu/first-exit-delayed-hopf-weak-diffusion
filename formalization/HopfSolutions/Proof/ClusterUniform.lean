module

public import HopfSolutions.Proof.Cluster

/-! Locally uniform control of the clock and all derivatives near a regular limiting point. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Geometry

open Packet

lemma shrink {z : ℂ} {P : ℕ → ℂ → Prop}
    (h : ∀ᶠ u : ℕ × ℂ in atTop ×ˢ 𝓝 z, P u.1 u.2) :
    ∃ r > (0:ℝ), ∀ᶠ k in atTop, ∀ w ∈ Metric.ball z r, P k w := by
  obtain ⟨s,hs,he⟩ := mem_prod_iff_right.mp h
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hs
  exact ⟨r,hr,he.mono fun k hk w hw => hk w (hr' hw)⟩

lemma joint_of_uniform {U : Set ℂ} {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {z : ℂ}
    (hf : TendstoLocallyUniformlyOn F f atTop U) (h : ContinuousAt f z)
    (ho : IsOpen U) (hz : z ∈ U) :
    Tendsto (fun u : ℕ × ℂ => F u.1 u.2) (atTop ×ˢ 𝓝 z) (𝓝 (f z)) := by
  have he := ho.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp hf z hz
  rw [tendsto_uniformity_iff_dist_tendsto_zero] at he
  have hh : Tendsto (fun u : ℕ × ℂ => f u.2) (atTop ×ˢ 𝓝 z) (𝓝 (f z)) :=
    h.tendsto.comp tendsto_snd
  have hr := tendsto_iff_dist_tendsto_zero.mp hh
  rw [tendsto_iff_dist_tendsto_zero]
  have ht := he.add hr
  rw [zero_add] at ht
  refine squeeze_zero (fun _ => dist_nonneg) ?_ ht
  exact fun u => (dist_triangle _ (f u.2) _).trans_eq
    (congrArg (· + dist (f u.2) (f z)) (dist_comm _ _))

namespace Cluster

variable {a : Data} {e : ℕ → ℝ} {ξ α t : ℝ} (h : Cluster a e ξ α t)
  {z : ℂ}

include h

lemma local_limit (ha : a.Valid) (hz : regular a (wave a ξ α) z) :
    ∃ r > (0:ℝ), (∀ᶠ k in atTop, ∀ w ∈ Metric.ball z r, regular a (series a (e k)) w) ∧
      TendstoLocallyUniformlyOn (fun k => spatial a (e k))
        (patch a (wave a ξ α) t) atTop (Metric.ball z r) := by
  obtain ⟨r,hr,he⟩ := shrink (P := fun n w => regular a (series a (e n)) w) (h.joint ha hz).1
  obtain ⟨s,hs,hg⟩ := Metric.mem_nhds_iff.mp (regular_event (wave_diff ha _ _) hz)
  refine ⟨min r s,lt_min hr hs,he.mono fun k hk _ hw =>
    hk _ (Metric.ball_subset_ball (min_le_left _ _) hw),?_⟩
  rw [Metric.isOpen_ball.tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro w hw
  have hh := hg (Metric.ball_subset_ball (min_le_right _ _) hw)
  have hc := (regular_analytic (wave_diff ha ξ α) hh t).continuousAt
  exact ((hc.tendsto.comp tendsto_snd).prodMk_nhds
    (h.joint ha hh).2).mono_right (nhds_le_uniformity _)

lemma joint_deriv (ha : a.Valid) (hz : regular a (wave a ξ α) z) (j : ℕ) :
    Tendsto (fun u : ℕ × ℂ => iteratedDeriv j (spatial a (e u.1)) u.2)
      (atTop ×ˢ 𝓝 z) (𝓝 (iteratedDeriv j (patch a (wave a ξ α) t) z)) := by
  obtain ⟨r,hr,he,hf⟩ := h.local_limit ha hz
  have hm := iter_limit Metric.isOpen_ball hf (he.mono fun n hn w hw =>
    regular_analytic (smooth _ _) (hn w hw) _) j
  exact joint_of_uniform hm (iter_analytic (regular_analytic (wave_diff ha _ _) hz t) j).continuousAt
    Metric.isOpen_ball (Metric.mem_ball_self hr)

end Cluster

end Geometry
end DelayedHopf
