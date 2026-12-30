module

public import HopfSolutions.Proof.Charts
public import HopfSolutions.Proof.Separated

/-! Uniform estimates at moving levels, including the earliest level and both sides of each finite band. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Geometry


variable {a : Data} {η x h v : ℝ} {n : ℕ}

open Clock

lemma Chart.real (he : Chart a η x n) :
    ∃ j ∈ Icc 1 (n+1), ∀ y : ℝ, |y-x| < tiny n →
      (∀ i : ℕ, DifferentiableAt ℝ (iteratedDeriv i (fun w : ℝ => gap a η w)) y) ∧
      tiny n ≤ |iteratedDeriv j (fun w : ℝ => gap a η w) y| := by
  obtain ⟨_,j,hj,G,ha,hb,hg⟩ := he
  refine ⟨j,hj,fun y hy => ?_⟩
  have hY : (y:ℂ) ∈ Metric.ball (x:ℂ) (tiny n) := by rwa [Metric.mem_ball,dist_real]
  have hr : ∀ᶠ w : ℝ in 𝓝 y, G w = gap a η w := by
    have hM : y ∈ Metric.ball x (tiny n) := by rwa [Metric.mem_ball,Real.dist_eq]
    filter_upwards [Metric.isOpen_ball.mem_nhds hM] with w hw
    exact (hg w (by rwa [Metric.mem_ball,Real.dist_eq] at hw)).2
  have hl := (hb _ hY).2
  rw [(restriction (g := fun z : ℝ => gap a η z) (ha _ hY) hr j).self_of_nhds,
    Complex.norm_real,Real.norm_eq_abs] at hl
  exact ⟨smooth_restriction (ha _ hY) hr,hl⟩

lemma strip_meas (ha : a.Valid) (η h v : ℝ) : MeasurableSet (Clock.strip a η h v) := by
  have he : Clock.strip a η h v =
      sublevel a η (h+v) ∩ ⋂ n, (sublevel a η (h-v-tiny n))ᶜ := by
    ext X
    simp only [Clock.strip,mem_ofPred_eq,mem_inter_iff,mem_iInter,mem_compl_iff,sublevel_iff,abs_le]
    constructor
    · rintro ⟨hX,hb⟩
      exact ⟨⟨hX,by linarith⟩,fun i h' => by linarith [tiny_pos i,h'.2]⟩
    rintro ⟨⟨hX,hb⟩,hh⟩
    refine ⟨hX,?_,by linarith⟩
    by_contra! hc
    obtain ⟨i,hi⟩ := (tiny_zero.eventually_lt_const
      (show 0 < h-v-gap a η X by linarith)).exists
    exact hh i ⟨hX,by linarith⟩
  rw [he]
  exact (closed_sublevel ha _ _).measurableSet.inter (MeasurableSet.iInter fun _ =>
    (closed_sublevel ha _ _).measurableSet.compl)

lemma local_band (hu : ∀ y : ℝ, (y:Space) ∈ sublevel a η (3*tiny n) → Chart a η y n)
    (hh : h ∈ Icc 0 (2*tiny n)) (hv : v ∈ Ioc 0 (tiny n))
    {E : Set ℝ} (he : ∀ y ∈ E, (y:Space) ∈ Clock.strip a η h v)
    (hd : ∀ y ∈ E, ∀ z ∈ E, |y-z| < tiny n) :
    volume.real E ≤ constant (tiny n) (n+1) * v^(((n+1:ℕ):ℝ)⁻¹) := by
  have ht := tiny_pos n
  have hv' := hv.1
  rcases E.eq_empty_or_nonempty with h0|⟨z,hz⟩
  · rw [h0,measureReal_empty]; unfold constant; positivity
  have hg := he z hz
  have hc := hu z ((sublevel_iff _ _ _ _).mpr
    ⟨hg.1,by linarith [(abs_le.mp hg.2).2,hh.2,hv.2]⟩)
  obtain ⟨j,hj,hr⟩ := hc.real
  have hi : ∀ y ∈ Ioo (z-tiny n) (z+tiny n), |y-z| < tiny n :=
    fun y hy => abs_lt.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
  refine local_length (f := fun y : ℝ => gap a η y) (h := h) ⟨ht,tiny_le n⟩ hj hv
    (fun i y hy => (hr _ (hi y hy)).1 i) (fun y hy => (hr _ (hi y hy)).2) ?_
  intro y hy
  have hb := abs_lt.mp (hd y hy z hz)
  exact ⟨⟨by linarith,by linarith⟩,(he y hy).2⟩

end Geometry
end DelayedHopf
