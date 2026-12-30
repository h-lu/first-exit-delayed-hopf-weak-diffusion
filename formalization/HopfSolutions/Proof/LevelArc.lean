module

public import HopfSolutions.Proof.Quantile
public import Mathlib.Analysis.Complex.Schwarz

/-! Short arcs between successive levels. The local slope estimate uses the Schwarz lemma on the complex extension. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Clock


variable {a : Data} {η h k g r K : ℝ}

lemma projected_length {U : Set Space} (hm : MeasurableSet U) (x : ℝ) :
    2*π * dx.real U = volume.real {y : ℝ | (y:Space) ∈ U ∧ y ∈ Ioc x (x+2*π)} := by
  have h := AddCircle.add_projection_respects_measure (2*π) x hm
  rw [AddCircle.volume_eq_smul_haarAddCircle,smul_apply,smul_eq_mul] at h
  have he := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at he
  exact he

lemma arc_lower {U : Set Space} (hm : MeasurableSet U) {x b : ℝ}
    (hb : b ≤ 2*π) (hi : ∀ y ∈ Ioc x (x+b), (y:Space) ∈ U) :
    b ≤ 2*π * dx.real U := by
  rw [projected_length hm x]
  have hu : Ioc x (x+b) ⊆ {y : ℝ | (y:Space) ∈ U ∧ y ∈ Ioc x (x+2*π)} :=
    fun y hy => ⟨hi y hy,hy.1,hy.2.trans (add_le_add_right hb _)⟩
  have hm' : volume {y : ℝ | (y:Space) ∈ U ∧ y ∈ Ioc x (x+2*π)} ≠ ⊤ :=
    measure_ne_top_of_subset (fun y hy => hy.2) (measure_Ioc_lt_top.ne)
  apply le_trans _ (measureReal_mono hu hm')
  rw [Real.volume_real_Ioc,add_sub_cancel_left]
  exact le_max_left _ _

lemma level_point (ha : a.Valid) (hm : IsLeast (times a η) (tStar a η))
    (hh : 0 ≤ h) (hk : h ≤ k) (hk' : cdf a η k < 1) :
    ∃ x : ℝ, arrival a η x = ↑(tStar a η + h) := by
  obtain ⟨X,hX⟩ := hm.1
  have hout : ∃ Y, Y ∉ sublevel a η k := by
    by_contra! hn
    have hu : sublevel a η k = univ := eq_univ_of_forall hn
    simp [cdf, hu, Measure.real] at hk'
  obtain ⟨Y,hY⟩ := hout
  let t := tStar a η + h
  let v := 2*a.M / Real.exp (t * (2*a.M))
  have hM := mul_pos zero_lt_two ha.M_pos
  have hv : 0 < v := div_pos hM (Real.exp_pos _)
  have hhi : v ≤ S a η X := (arrival_le ha η t X).mp (by
    rw [hX,WithTop.coe_le_coe]
    exact le_add_of_nonneg_right hh)
  have hlo : S a η Y ≤ v := le_of_not_ge fun hu => hY
    (sublevel_mono a η hk ((arrival_le ha η t Y).mpr hu))
  obtain ⟨Z,hZ⟩ := intermediate_value_univ Y X (S_cont a η) (show v ∈ Icc _ _ from ⟨hlo,hhi⟩)
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective Z
  have hZ' : S a η x = v := hZ
  refine ⟨x,?_⟩
  rw [arrival_eq (hv.trans_eq hZ'.symm),hZ',value]
  have he : 2*a.M / v = Real.exp (t*(2*a.M)) := by
    unfold v
    field_simp [ha.M_pos.ne']
  rw [he,Real.log_exp,mul_div_cancel_right₀ _ hM.ne']

def Local (a : Data) (η g r K : ℝ) : Prop :=
  ∀ x : ℝ, (x : Space) ∈ sublevel a η (3*g) →
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (Metric.ball (x:ℂ) r) ∧
      (∀ z ∈ Metric.ball (x:ℂ) r, ‖G z‖ ≤ K) ∧
      ∀ y : ℝ, |y-x| < r → arrival a η y ≠ ⊤ ∧ G y = gap a η y

lemma local_lattice (hl : Lattice a g) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧ ∀ᶠ η in 𝓝[>] (0:ℝ), Local a η g r K := by
  obtain ⟨_,_,_,_,r,K,_,_,hr,hK,h⟩ := hl
  exact ⟨r,K,hr,hK,h.mono fun _ he x hx => (he.1 x hx).2.2⟩

lemma dist_real (x y : ℝ) : dist (y:ℂ) (x:ℂ) = |y-x| := by
  rw [dist_eq_norm_sub,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

lemma Local.gap_le (hl : Local a η g r K) (hr : 0 < r) {x y : ℝ}
    (hx : (x:Space) ∈ sublevel a η (3*g)) (hy : |y-x| < r) :
    arrival a η y ≠ ⊤ ∧ |gap a η y - gap a η x| ≤ 2*K/r * |y-x| := by
  obtain ⟨G,hg,hb,he⟩ := hl x hx
  have hd := hg.differentiableOn
  have hm : MapsTo G (Metric.ball (x:ℂ) r) (Metric.closedBall (G x) (2*K)) := by
    intro z hz
    rw [Metric.mem_closedBall,dist_eq_norm_sub,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hb z hz) (hb x (Metric.mem_ball_self hr)))
  have hy' : (y:ℂ) ∈ Metric.ball (x:ℂ) r := by rwa [Metric.mem_ball,dist_real]
  have hu := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hm hy'
  rw [(he y hy).2,(he x (by simpa)).2,dist_real,dist_real] at hu
  exact ⟨(he y hy).1,hu⟩

end Clock
end DelayedHopf
