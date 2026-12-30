module

public import HopfSolutions.Proof.FactorCircle

/-! Passing the compact estimates to the frozen factor disks and real derivative test. -/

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

open Geometry (tiny size)

def Good (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (x : ℝ) (n : ℕ) : Prop :=
  (∃ j ≤ n+1, tiny n ≤ ‖iteratedDeriv j (readout a b η χ u) x‖) ∧
  ∃ D : ZeroDisk, tiny n ≤ D.R ∧ |x-D.x| ≤ D.R/2 ∧
    FactorDisk a b η χ u (n+1) (size n) D ∧ (a.p ∉ exceptional → D.k = 0)

lemma Window.disk (h : Window a b η χ u₀ x R K f)
    (hr : 0 < r) (hr' : 5*r ≤ R) (hv : 0 < v)
    (hl : ∀ z ∈ sphere (x:ℂ) r, v ≤ ‖f z‖)
    (he : a.p ∉ exceptional → ∀ z ∈ ball (x:ℂ) r, f z ≠ 0)
    (hd : K < v*2^d) (hM : ∀ j ≤ d, cost K r v j ≤ M)
    (hn : d ≤ n) (hm : M ≤ size n) :
    ∃ D : ZeroDisk, D.x = x ∧ D.R = r/2 ∧ FactorDisk a b η χ u₀ (n+1) (size n) D ∧
      (a.p ∉ exceptional → D.k = 0) := by
  have hb := h.bound.mono hr'
  obtain ⟨j,hj,Z,G,hg,hj'⟩ : ∃ j ≤ d, ∃ Z G, Split f x r K j Z G ∧
      (a.p ∉ exceptional → j = 0) := by
    by_cases ha : a.p ∉ exceptional
    · exact ⟨0,Nat.zero_le _,_,_,split_trivial hb (he ha),fun _ => rfl⟩
    obtain ⟨j,hj,Z,G,hs⟩ := split_exists hr hv hb hl hd
    exact ⟨j,hj,Z,G,hs,fun h => False.elim (ha h)⟩
  refine ⟨⟨x,r/2,j,Z⟩,rfl,rfl,?_,hj'⟩
  simp only [FactorDisk,mul_div_cancel₀ r two_ne_zero]
  refine ⟨hj.trans (hn.trans (Nat.le_succ _)),hg.roots,f,G,?_,?_,?_,?_⟩
  · exact h.bound.an.mono (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by linarith)))
  · exact hg.bound.an.mono (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by linarith)))
  · exact fun _ hy => h.axis _ (by linarith)
  exact fun z hz => ⟨hg.product z,hg.regular z hz,(hg.estimate hr hv hl hz).trans
    ((hM j hj).trans hm)⟩

variable {Y : ℕ → ℝ} {N : ℕ → ℕ}

theorem Converges.good (h : Converges a b e p U x R K F f)
    (q : Transfer.Choice a χ₀ B b) (law : ArcLaw) (hs : Sequence a b e p U Y)
    (hy : Tendsto Y atTop (𝓝 x)) (hn : Tendsto N atTop atTop) :
    ∀ᶠ k in atTop, Good a b (e k) (p k) (U k) (Y k) (N k) := by
  obtain ⟨r,v,hr,hr',hv,hh⟩ := h.separate q law hs hy
  obtain ⟨d,hd⟩ := count_bound K hv
  obtain ⟨M,_,hM⟩ := cost_bound K r v d
  obtain ⟨j,hj⟩ := h.finite q law hs
  have ht := (h.reads hy j).norm
  have hu := (Geometry.tiny_zero.comp hn).eventually_lt ht (norm_pos_iff.mpr hj)
  filter_upwards [h.window,hh,hn.eventually (eventually_ge_atTop d),
    (Geometry.size_top.comp hn).eventually (eventually_ge_atTop M),
    (Geometry.tiny_zero.comp hn).eventually_le_const (half_pos hr),
    hy.eventually (closedBall_mem_nhds x (by positivity : 0 < r/2/2)),
    hn.eventually (eventually_ge_atTop j),hu] with k hk hvk hdk hmk hrk hyk hjk huk
  obtain ⟨D,hx',hs',hf,he⟩ := hk.disk hr hr' hv hvk.1 hvk.2 hd hM hdk hmk
  refine ⟨⟨j,hjk.trans (Nat.le_succ _),huk.le⟩,D,hs'.symm ▸ hrk,?_,hf,he⟩
  rw [hx',hs',← Real.dist_eq]
  exact hyk


theorem uniform_good (q : Transfer.Choice a χ₀ B b) (law : ArcLaw)
    (hr : 0 < R) (hK : 0 < K) (hw : Extensions a b χ₀ R K) :
    ∃ n, Uniform a (tiny n) fun η χ u =>
      ∀ x ∈ Icc 0 (2*π), (x:Space) ∈ sublevel a η b.g₀ → Good a b η χ u x n := by
  by_contra h
  have hf (n : ℕ) : ∃ η χ u x, η ∈ Ioo 0 (tiny n) ∧ |χ| ≤ tiny n ∧ Mild a η (-beta χ) u ∧
      x ∈ Icc 0 (2*π) ∧ (x:Space) ∈ sublevel a η b.g₀ ∧ ¬ Good a b η χ u x n := by
    by_contra! hn
    apply h
    refine ⟨n,?_⟩
    filter_upwards [self_mem_nhdsWithin,eta_tendsto.eventually_lt_const (Geometry.tiny_pos n)]
      with η he ht χ hh u hu x hx hs
    exact hn _ _ _ _ ⟨he,ht⟩ hh hu hx hs
  choose e p U Y he using hf
  have ht : Tendsto e atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds Geometry.tiny_zero
      (fun n => (he n).1.1.le) (fun n => (he n).1.2.le),Eventually.of_forall fun n => (he n).1.1⟩
  have hp : Tendsto p atTop (𝓝 0) := squeeze_zero_norm
    (fun n => by rw [Real.norm_eq_abs]; exact (he n).2.1) Geometry.tiny_zero
  have hs : Sequence a b e p U Y := ⟨ht,hp,Eventually.of_forall fun k => (he k).2.2.1,
    Eventually.of_forall fun k => (he k).2.2.2.2.1⟩
  obtain ⟨x,_,φ,hφ,hy⟩ := isCompact_Icc.tendsto_subseq (x := Y) fun n => (he n).2.2.2.1
  have hs' := hs.comp hφ.tendsto_atTop
  obtain ⟨ψ,F,f,hψ,hf⟩ := hs'.compact q.phase hr hK hw hy
  obtain ⟨k,hk⟩ := (hf.good q law (hs'.comp hψ.tendsto_atTop)
    (hy.comp hψ.tendsto_atTop) (hφ.tendsto_atTop.comp hψ.tendsto_atTop)).exists
  exact (he (φ (ψ k))).2.2.2.2.2 hk

end Factor
end DelayedHopf
