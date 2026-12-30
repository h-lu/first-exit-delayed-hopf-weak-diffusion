module

public import HopfSolutions.Proof.FactorWindow

/-! Finite-order and nonexceptional lower bounds at a moving center of convergence. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Factor

open Metric

variable {a : Data} {b : Setup} {η χ χ₀ B K M A s t r R v u x y ε δ : ℝ}
variable {z w c : ℂ} {f g G : ℂ → ℂ} {F : ℕ → ℂ → ℂ} {m n d : ℕ}
variable {e p : ℕ → ℝ} {U : ℕ → Trajectory} {u₀ : Trajectory}

variable {Y : ℕ → ℝ}
namespace Converges
variable (h : Converges a b e p U x R K F f)
include h

lemma local_unif : TendstoLocallyUniformlyOn F f atTop (ball (x:ℂ) R) :=
  (h.uniform.mono ball_subset_closedBall).tendstoLocallyUniformlyOn

lemma an : AnalyticOnNhd ℂ f (ball (x:ℂ) R) :=
  (h.local_unif.differentiableOn (h.window.mono fun _ hk =>
    (hk.bound.an.mono ball_subset_closedBall).differentiableOn) isOpen_ball).analyticOnNhd isOpen_ball

lemma at_center : AnalyticAt ℂ f x := h.an _ (mem_ball_self h.pos)

lemma reads (hy : Tendsto Y atTop (𝓝 x)) (n : ℕ) :
    Tendsto (fun k => iteratedDeriv n (readout a b (e k) (p k) (U k)) (Y k))
      atTop (𝓝 (iteratedDeriv n f x)) := by
  have ht := Geometry.iter_limit isOpen_ball h.local_unif
    (h.window.mono fun _ hk => hk.bound.an.mono ball_subset_closedBall) n
  have hj := Geometry.joint_of_uniform ht (Geometry.iter_analytic h.at_center n).continuousAt
    isOpen_ball (mem_ball_self h.pos)
  refine (hj.comp (tendsto_id.prodMk hy.ofReal)).congr' ?_
  filter_upwards [h.window,hy.eventually (ball_mem_nhds x h.pos)] with k hk hv
  rw [Real.dist_eq] at hv
  exact hk.deriv hv n

lemma nonzero (q : Transfer.Choice a χ₀ B b) (law : ArcLaw) (hs : Sequence a b e p U Y) :
    ¬ ∀ᶠ z : ℂ in 𝓝 (x:ℂ), f z = 0 := by
  intro he
  apply Rigidity.nonflat (x := x) q law hs.eta hs.phase hs.mild
  filter_upwards [Complex.continuous_ofReal.continuousAt.tendsto.eventually he,
    ball_mem_nhds x h.pos] with y hy hm
  rw [mem_ball,Real.dist_eq] at hm
  have hw : (y:ℂ) ∈ closedBall (x:ℂ) R := by
    simpa [mem_closedBall,dist_eq_norm,← Complex.ofReal_sub] using hm.le
  refine ⟨h.window.mono fun _ hk => (hk.axis _ hm).1,?_⟩
  rw [← hy]
  exact (h.uniform.tendsto_at hw).congr' (h.window.mono fun _ hk => (hk.axis _ hm).2)

lemma off (q : Transfer.Choice a χ₀ B b) (law : ArcLaw) (hs : Sequence a b e p U Y)
    (hy : Tendsto Y atTop (𝓝 x)) (hn : a.p ∉ exceptional) : f x ≠ 0 := by
  obtain ⟨v,hL,hv⟩ := ((q.lower law).and self_mem_nhdsWithin).exists
  have hv' : 0 < v := hv
  have hp : Tendsto (fun k => |p k|) atTop (𝓝 0) := by simpa using hs.phase.abs
  have ht := h.reads hy 0
  simp only [iteratedDeriv_zero] at ht
  refine norm_pos_iff.mp (hv'.trans_le (ge_of_tendsto ht.norm ?_))
  filter_upwards [hs.mild,hs.sub,hs.eta.eventually self_mem_nhdsWithin,
    (tendsto_nhdsWithin_iff.mp hs.eta).1.eventually_lt_const hv',hp.eventually_le_const hv']
    with k hm hx he hh hc
  exact (le_min_iff.mp (hL hn _ ⟨he,hh⟩ _ hc _ hm _ hx)).2

lemma finite (q : Transfer.Choice a χ₀ B b) (law : ArcLaw) (hs : Sequence a b e p U Y) :
    ∃ n : ℕ, iteratedDeriv n f x ≠ 0 := by
  by_cases he : f x = 0
  · obtain ⟨n,_,hn⟩ := Geometry.nonflat h.at_center
      (fun he' => h.nonzero q law hs (he'.mono fun _ h' => h'.trans he))
    exact ⟨n,hn⟩
  exact ⟨0,by simpa⟩

end Converges

end Factor
end DelayedHopf
