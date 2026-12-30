module

public import HopfSolutions.Proof.OuterMesh

/-! Uniform time and input neighborhoods on compact subsets of the branch. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Outer

open DiskFlow Slit Carrier Taylor

variable {a : Data} {η χ χ₀ r R K B C D T δ ε s : ℝ} {t z w v : ℂ}
variable {i : Channel} {j : Side} {X : Space} {A : Waves} {W : Space → Factors}
variable {u b : State} {n k : ℕ}

abbrev Point := State × ℂ

def hop (a : Data) (n : ℕ) (t : ℂ) := stride (productTime a t) n

lemma hop_diff (a : Data) (n : ℕ) : Differentiable ℂ (hop a n) :=
  (product_entire a).mul_const _

structure Valid (a : Data) (n : ℕ) (D K : ℝ) (x : Point) : Prop where
  tube : Tube x.1 (productTime a x.2) ‖hop a n x.2‖
  good : Good x.1 (hop a n x.2) D n
  size : ‖sum x.1 (hop a n x.2) n‖ ≤ K

def Zone (a : Data) (x : Point) (K : ℝ) : Prop :=
  ∃ (n : ℕ) (D : ℝ), 0 < n ∧ 0 < D ∧
    ∀ y : Point, dist y x ≤ K⁻¹ → Valid a n D K y

lemma local_valid (a : Data) (h : Clear (squares u) (productTime a t)) :
    ∃ (n : ℕ) (D K : ℝ), 0 < n ∧ 0 < D ∧ 0 < K ∧
      ∀ᶠ y in 𝓝 (squares u,t), Valid a n D K y := by
  obtain ⟨δ,hδ,hv⟩ := h.near
  have hp : Continuous (fun x : Point => (x.1,productTime a x.2)) :=
    continuous_fst.prodMk ((product_entire a).continuous.comp continuous_snd)
  have hh := hp.continuousAt (x := (squares u,t)) |>.eventually hv
  obtain ⟨n,D,hn,hD,he,hg⟩ := exists_mesh hδ hv.self_of_nhds
  have hq := (hop_diff a n).continuous.comp (continuous_snd (X := State))
  obtain ⟨hg',hc⟩ := Good.near (x := (squares u,t)) hg hD continuous_fst hq
  let c := ‖sum (squares u) (hop a n t) n‖
  refine ⟨n,D,c+1,hn,hD,by unfold c; positivity,?_⟩
  have hm : ‖sum (squares u) (hop a n t) n‖ < c+1 := by dsimp [c]; linarith
  filter_upwards [hh,hg',hc.norm.eventually (gt_mem_nhds hm),
    hq.norm.continuousAt.eventually (gt_mem_nhds he)] with y hy h1 h2 h3
  exact ⟨fun s hs w hw => hy s hs w (hw.trans h3.le),h1,h2.le⟩

lemma zone_near (a : Data) (h : Clear (squares u) (productTime a t)) :
    ∃ K > (0:ℝ), ∀ᶠ y in 𝓝 (squares u,t), Zone a y K := by
  obtain ⟨n,D,B,hn,hD,hB,hv⟩ := local_valid a h
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hv
  let K := max B (r/2)⁻¹
  have hk : 0 < K := lt_max_of_lt_left hB
  have hl : K⁻¹ ≤ r/2 := (inv_le_comm₀ hk (half_pos hr)).mpr (le_max_right ..)
  refine ⟨K,hk,?_⟩
  filter_upwards [Metric.ball_mem_nhds (squares u,t) (half_pos hr)] with x hx
  refine ⟨n,D,hn,hD,?_⟩
  intro y hy
  have hh := hb (show y ∈ Metric.ball (squares u,t) r from
    (dist_triangle y x _).trans_lt ((add_lt_add_of_le_of_lt (hy.trans hl)
      (Metric.mem_ball.mp hx)).trans_eq (add_halves _)))
  exact ⟨hh.tube,hh.good,hh.size.trans (le_max_left ..)⟩

def base (x : Point) : Point := (squares x.1,x.2)

lemma zone {S : Set Point} (a : Data) (hc : IsCompact S)
    (h : ∀ x ∈ S, Clear (squares x.1) (productTime a x.2)) :
    ∃ K > (0:ℝ), ∀ x ∈ S, Zone a (base x) K := by
  have hb : Continuous base := by unfold base squares; fun_prop
  obtain ⟨r,K,hr,hK,hz⟩ := uniform_zone (hc.image hb)
    (P := fun y B => 0 < B ∧ Zone a y B)
    (by
      rintro y B C hbc ⟨hB,n,D,hn,hD,hg⟩
      refine ⟨hB.trans_le hbc,n,D,hn,hD,?_⟩
      intro w hw
      have hh := hg w (hw.trans (inv_anti₀ hB hbc))
      exact ⟨hh.tube,hh.good,hh.size.trans hbc⟩)
    (by
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨B,hB,he⟩ := zone_near a (h x hx)
      exact ⟨B,hB,he.mono fun y hy => ⟨hB,hy⟩⟩)
  exact ⟨K,hK,fun x hx => (hz _ (mem_image_of_mem base hx) _ (by simpa using hr.le)).2⟩

end Outer
end DelayedHopf
