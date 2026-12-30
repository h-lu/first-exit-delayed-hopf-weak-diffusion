module

public import HopfSolutions.Proof.EntireApprox
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Uniform approximation by entire functions is preserved by continuous averaging. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf


namespace Approximable

variable {S : Set ℂ}

def family (S : Set ℂ) : Set C(S,ℂ) :=
  {u | ∃ f : ℂ → ℂ, Approximable S f ∧ ∀ z : S, f z = u z}

lemma closed_family [CompactSpace S] : IsClosed (family S) := by
  rw [isClosed_iff_frequently]
  intro u hu
  refine ⟨fun z => if h : z ∈ S then u ⟨z,h⟩ else 0,?_,fun z => by simp [z.property]⟩
  intro ε hε
  obtain ⟨v,⟨f,hf,hv⟩,hd⟩ := (hu.and_eventually
    (Metric.eventually_nhds_iff.mpr ⟨ε/2,half_pos hε,
      fun _ ht => show dist _ u < ε/2 from ht⟩)).exists
  obtain ⟨g,hg,he⟩ := hf _ (half_pos hε)
  refine ⟨g,hg,fun z hz => ?_⟩
  simp only [dite_eq_left hz]
  have ha : ‖u ⟨z,hz⟩-f z‖ ≤ ε/2 := by
    rw [← dist_eq_norm,dist_comm,show f z = v ⟨z,hz⟩ from hv ⟨z,hz⟩]
    exact (ContinuousMap.dist_apply_le_dist _).trans hd.le
  exact (norm_sub_le_norm_sub_add_norm_sub _ (f z) _).trans
    ((add_le_add ha (he z hz)).trans_eq (add_halves _))

lemma convex_family (hS : IsCompact S) : Convex ℝ (family S) := by
  rintro u ⟨f,hf,h⟩ v ⟨g,hg,k⟩ a b _ _ _
  refine ⟨_,((const (a:ℂ)).mul hf hS).add ((const (b:ℂ)).mul hg hS),fun z => ?_⟩
  rw [h,k]
  simp [Complex.real_smul]

lemma average {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (hS : IsCompact S)
    {f : X → ℂ → ℂ} (hc : Continuous fun x : X × S => f x.1 x.2)
    (ha : ∀ᵐ x ∂μ, Approximable S (f x))
    (hi : letI := isCompact_iff_compactSpace.mp hS
          ∀ g : C(X,C(S,ℂ)), Integrable g μ) :
    Approximable S (fun z => ∫ x, f x z ∂μ) := by
  let _ := isCompact_iff_compactSpace.mp hS
  let g : C(X,C(S,ℂ)) := (⟨_,hc⟩ : C(X × S,ℂ)).curry
  obtain ⟨h,hh,he⟩ := (convex_family hS).integral_mem closed_family
    (f := g) (ha.mono fun x hx => ⟨f x,hx,fun _ => rfl⟩) (hi g)
  apply hh.congr
  intro z hz
  have ht := he ⟨z,hz⟩
  rw [ContinuousMap.integral_apply (hi g)] at ht
  exact ht

lemma unit {f : ℝ → ℂ → ℂ} (hS : IsCompact S)
    (hc : Continuous fun x : ℝ × S => f x.1 x.2)
    (ha : ∀ t ∈ Icc (0:ℝ) 1, Approximable S (f t)) :
    Approximable S (fun z => ∫ t in (0:ℝ)..1, f t z) := by
  have h : IsProbabilityMeasure (volume.restrict (Ioc (0:ℝ) 1)) :=
    ⟨by simp [Measure.restrict_apply,Real.volume_Ioc]⟩
  simp only [intervalIntegral.integral_of_le zero_le_one]
  apply average hS hc
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact ha t ⟨ht.1.le,ht.2⟩
  let _ := isCompact_iff_compactSpace.mp hS
  intro g
  exact (g.continuous.intervalIntegrable 0 1).1

lemma post {f g : ℂ → ℂ} (hf : Approximable S f) (hg : Differentiable ℂ g)
    (hS : IsCompact S) : Approximable S (fun z => g (f z)) := by
  obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn hf.continuousOn
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0:ℂ) (M+1)).uniformContinuousOn_of_continuous
      hg.continuous.continuousOn) _ hε
  obtain ⟨v,hv,he⟩ := hf (min 1 (δ/2)) (by positivity)
  refine ⟨g ∘ v,hg.comp hv,fun z hz => ?_⟩
  rw [Function.comp_apply,← dist_eq_norm]
  apply le_of_lt
  apply hd
  · simpa using (hM z hz).trans (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
  · rw [Metric.mem_closedBall,dist_zero_right]
    have h := norm_sub_norm_le (v z) (f z)
    rw [norm_sub_rev] at h
    linarith [(he z hz).trans (min_le_left ..),hM z hz]
  · rw [dist_eq_norm]
    exact ((he z hz).trans (min_le_right ..)).trans_lt (half_lt_self hδ)

end Approximable

lemma continuous_unit {X : Type*} [TopologicalSpace X]
    {f : X → ℝ → ℂ} (hc : Continuous fun p : X × ℝ => f p.1 p.2) :
    Continuous fun x => ∫ t in (0:ℝ)..1, f x t := by
  let I := Icc (0:ℝ) 1
  let _ : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let g : C(X,C(I,ℂ)) :=
    (⟨fun p => f p.1 p.2, hc.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))⟩ : C(X × I,ℂ)).curry
  have hi (x) : IntervalIntegrable (f x) volume 0 1 :=
    (show Continuous (f x) from hc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable ..
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp (g.continuous.tendsto x) ε hε] with y hy
  rw [dist_eq_norm,← intervalIntegral.integral_sub (hi y) (hi x)]
  apply lt_of_le_of_lt _ hy
  have hh : ∀ t ∈ uIoc (0:ℝ) 1, ‖f y t - f x t‖ ≤ dist (g y) (g x) := by
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    rw [← dist_eq_norm]
    exact ContinuousMap.dist_apply_le_dist (f := g y) (g := g x) ⟨t,ht.1.le,ht.2⟩
  simpa only [sub_zero,abs_one,mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t => f y t - f x t) hh
end DelayedHopf
