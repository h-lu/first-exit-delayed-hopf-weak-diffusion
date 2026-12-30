module

public import HopfSolutions.Proof.Chart
public import HopfSolutions.Proof.LevelArc

/-! Compact selection of uniform disks, with periodic recentering. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Geometry


variable {a : Data} {η x x' : ℝ} {n : ℕ}

lemma Chart.transfer (e : (x:Space) = (x':Space)) (h : Chart a η x' n) : Chart a η x n := by
  obtain ⟨hu,j,hj,G,hA,hB,hG⟩ := h
  let b : ℂ := ((x'-x:ℝ):ℂ)
  have hm : MapsTo (fun z => z + b) (Metric.ball (x:ℂ) (tiny n))
      (Metric.ball (x':ℂ) (tiny n)) := by
    intro w hw
    change w+b ∈ _
    rw [Metric.mem_ball,dist_eq_norm] at hw ⊢
    rwa [show w+b-x' = w-x by unfold b; push_cast; ring]
  refine ⟨by rwa [e],j,hj,fun z => G (z+b),?_,?_,?_⟩
  · intro z hz
    exact (hA _ (hm hz)).comp (f := fun z => z + b)
      (analyticAt_id.add analyticAt_const)
  · intro z hz
    rw [iteratedDeriv_comp_add_const]
    exact hB _ (hm hz)
  intro y hy
  have ht := hG (y+(x'-x)) (by rwa [show y+(x'-x)-x'=y-x by ring])
  have he : ((y+(x'-x) : ℝ):Space) = (y:Space) := by
    rw [AddCircle.coe_add,AddCircle.coe_sub,e,sub_self,add_zero]
  rw [he,Complex.ofReal_add] at ht
  exact ht

lemma charts0 (ha : a.Valid) : ∃ n : ℕ, ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ x ∈ Icc 0 (2*π),
    (x:Space) ∈ sublevel a η (3*tiny n) → Chart a η x n := by
  obtain ⟨S,_,hS⟩ := Clock.clockExists ha
  by_contra hn
  have hfail : ∀ n, ∃ η x : ℝ, 0 < η ∧ η < tiny n ∧ |tStar a η| ≤ S ∧
      x ∈ Icc 0 (2*π) ∧ (x:Space) ∈ sublevel a η (3*tiny n) ∧ ¬ Chart a η x n := by
    intro n
    by_contra! hu
    apply hn
    refine ⟨n,?_⟩
    filter_upwards [hS,eta_small,eta_tendsto.eventually_lt_const (tiny_pos n)] with η hs he ht
    exact fun y => hu η y he.1 ht hs.2.2.1
  choose e y he using hfail
  have ht : Tendsto e atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tiny_zero
      (fun n => (he n).1.le) (fun n => (he n).2.1.le),Eventually.of_forall fun n => (he n).1⟩
  obtain ⟨P,hP,hb⟩ := Packet.bounded a
  have hcomp := hP.prod ((isCompact_Icc (a := (0:ℝ)) (b := 2*π)).prod
    (isCompact_Icc (a := -S) (b := S)))
  obtain ⟨⟨⟨ξ,α⟩,x,t⟩,_,φ,hφ,hf⟩ := hcomp.tendsto_subseq
    (x := fun i => ((Packet.shift a (e i),Packet.angle a (e i)),y i,tStar a (e i)))
    (fun i => ⟨hb _,(he i).2.2.2.1,abs_le.mp (he i).2.2.1⟩)
  have hc : Cluster a (e ∘ φ) ξ α t :=
    ⟨ht.comp hφ.tendsto_atTop,hf.fst_nhds.fst_nhds,hf.fst_nhds.snd_nhds,hf.snd_nhds.snd_nhds⟩
  obtain ⟨i,hi⟩ := (hc.charts ha (y := y ∘ φ) hf.snd_nhds.fst_nhds hφ.tendsto_atTop
    (fun i => (he (φ i)).2.2.2.2.1)).exists
  exact (he (φ i)).2.2.2.2.2 hi

lemma charts (ha : a.Valid) : ∃ n : ℕ, ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ x : ℝ,
    (x:Space) ∈ sublevel a η (3*tiny n) → Chart a η x n := by
  obtain ⟨n,h⟩ := charts0 ha
  refine ⟨n,h.mono fun η he x hx => ?_⟩
  let y := AddCircle.equivIco (2*π) 0 (x:Space)
  have ey : ((y.val):Space) = (x:Space) := AddCircle.coe_equivIco
  have hy : y.val ∈ Icc 0 (2*π) := ⟨y.property.1,by simpa using y.property.2.le⟩
  exact (he y hy (by rwa [ey])).transfer ey.symm

end Geometry
end DelayedHopf
