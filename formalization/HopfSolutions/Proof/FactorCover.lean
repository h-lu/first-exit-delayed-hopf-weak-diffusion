module

public import HopfSolutions.Proof.FactorDeleted

/-! A bounded finite list of factor disks covering the real sublevel. -/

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

open Geometry (tiny size tiny_pos size_pos)

def Ready (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (n : ℕ) :=
  ∀ y ∈ Icc 0 (2*π), (y:Space) ∈ sublevel a η b.g₀ → Good a b η χ u y n

structure CoversCut (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (n m : ℕ) (D : Cover) :
    Prop where
  count : D.m ≤ m
  factor : ∀ i, tiny n ≤ (D.disk i).R ∧ FactorDisk a b η χ u (n+1) (size n) (D.disk i)
  cover : ∀ y ∈ Icc 0 (2*π), (y:Space) ∈ sublevel a η b.g₀ →
    ∃ i, |y-(D.disk i).x| < (D.disk i).R
  empty : a.p ∉ exceptional → ∀ i, (D.disk i).k = 0

lemma selection (a : Data) (b : Setup) (n : ℕ) :
    ∃ m : ℕ, ∀ η χ u, Ready a b η χ u n → ∃ D, CoversCut a b η χ u n m D := by
  obtain ⟨t,_,hfin,hcov⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 2*π)).finite_cover_balls
    (div_pos (tiny_pos n) (by norm_num) : 0 < tiny n/4)
  let P := hfin.toFinset
  refine ⟨P.card,fun η χ u hu => ?_⟩
  let hit (z : ℝ) := ∃ y ∈ Icc 0 (2*π), (y:Space) ∈ sublevel a η b.g₀ ∧ y ∈ ball z (tiny n/4)
  let F := P.filter hit
  let W := F.equivFin.symm
  have hh (i : Fin F.card) : hit (W i) := (Finset.mem_filter.mp (W i).property).2
  choose Y hY hsub hball using hh
  have hg := fun i => (hu (Y i) (hY i) (hsub i)).2
  choose D hR hdist hf he using hg
  refine ⟨⟨F.card,D⟩,Finset.card_filter_le _ _,fun i => ⟨hR i,hf i⟩,?_,fun hn i => he i hn⟩
  intro y hy hx
  obtain ⟨z,hz,hy'⟩ := mem_iUnion₂.mp (hcov hy)
  have hz' : z ∈ F := Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hz, y,hy,hx,hy'⟩
  obtain ⟨i,hi⟩ := W.surjective ⟨z,hz'⟩
  have ht := hball i
  rw [hi] at ht
  have hl := dist_triangle_right y (Y i) z
  have hd : |y-Y i| < tiny n/2 := by
    rw [← Real.dist_eq]
    change dist (Y i) z < _ at ht
    linarith [mem_ball.mp hy']
  refine ⟨i,?_⟩
  change |y-(D i).x| < (D i).R
  linarith [hR i,hdist i,abs_sub_le y (Y i) (D i).x]

lemma Ready.derivative (h : Ready a b η χ u₀ n) (hx : (x:Space) ∈ sublevel a η b.g₀) :
    ∃ j ≤ n+1, tiny n ≤ ‖iteratedDeriv j (readout a b η χ u₀) x‖ := by
  let y := AddCircle.equivIco (2*π) 0 (x:Space)
  have ey : ((y.val):Space) = (x:Space) := AddCircle.coe_equivIco
  have hy : y.val ∈ Icc 0 (2*π) := ⟨y.property.1,by simpa using y.property.2.le⟩
  obtain ⟨j,hj,hd⟩ := (h y hy (by rwa [ey])).1
  refine ⟨j,hj,?_⟩
  let f := readout a b η χ u₀
  have he : f = fun z => f (z+(y.val-x)) := by
    funext z
    simp only [f,readout,AddCircle.coe_add,AddCircle.coe_sub,ey,sub_self,add_zero]
  change tiny n ≤ ‖iteratedDeriv j f x‖
  rw [he,iteratedDeriv_comp_add_const]
  simp only [show x+(y.val-x) = y.val by ring]
  exact hd


lemma factor_mono {D : ZeroDisk} (hf : FactorDisk a b η χ u₀ d K D) (h : K ≤ M) :
    FactorDisk a b η χ u₀ d M D := by
  obtain ⟨hd,hz,f,G,ha,hg,he,hb⟩ := hf
  exact ⟨hd,hz,f,G,ha,hg,he,fun z hz =>
    ⟨(hb z hz).1,(hb z hz).2.1,(hb z hz).2.2.trans h⟩⟩

theorem order (q : Transfer.Choice a χ₀ B b) (law : ArcLaw)
    (hr : 0 < R) (hK : 0 < K) (hw : Extensions a b χ₀ R K) :
    ∃ (δ : ℝ) (d : ℕ) (C : Covers), 0 < δ ∧ 0 < d ∧ OrderWith a b δ d C := by
  obtain ⟨n,hn⟩ := uniform_good q law hr hK hw
  obtain ⟨m,hm⟩ := selection a b n
  let _ : Nonempty Cover := ⟨⟨0,Fin.elim0⟩⟩
  let C : Covers := fun η χ u => Classical.epsilon (CoversCut a b η χ u n m)
  let M := max (size n) ((m:ℝ)*↑(n+1)*4)
  refine ⟨tiny n,n+1,C,tiny_pos _,Nat.succ_pos _,tiny n,tiny n,M,m,tiny_pos _,tiny_pos _,
    (size_pos n).trans_le (le_max_left ..),?_⟩
  filter_upwards [hn,self_mem_nhdsWithin,eta_tendsto.eventually_le_const
    (by positivity : (0:ℝ) < π/2)] with η hη he ht χ hc u hu
  have h : Ready a b η χ u n := hη χ hc u hu
  have hD : CoversCut a b η χ u n m (C η χ u) := Classical.epsilon_spec (hm _ _ _ h)
  refine ⟨fun _ hx => h.derivative hx,hD.count,fun i =>
    ⟨(hD.factor i).1,factor_mono (hD.factor i).2 (le_max_left ..)⟩,
    hD.cover,omitted_meas _ _,?_,fun hp => omitted_empty (hD.empty hp)⟩
  apply (omitted_length he (by linarith) hD.count (d := n+1) (fun i => (hD.factor i).2.1)).trans
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (le_of_lt he)

lemma restrict {C : Covers} (h : OrderWith a b χ₀ d C) (hδ : δ ≤ χ₀) :
    OrderWith a b δ d C := by
  obtain ⟨c,r,K,N,hc,hr,hK,hh⟩ := h
  exact ⟨c,r,K,N,hc,hr,hK,hh.mono fun _ hη χ hχ => hη χ (hχ.trans hδ)⟩

end Factor
end DelayedHopf
