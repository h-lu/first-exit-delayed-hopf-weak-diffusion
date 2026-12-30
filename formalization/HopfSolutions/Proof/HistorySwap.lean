module

public import HopfSolutions.Proof.HistoryRegular

/-! A triangular integration lemma allowing an integrable singularity on the diagonal. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace EvenFlow

open Arc


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {a b x v B : ℝ} {F G : ℝ → ℝ → E}

def region (b : ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < b}
def box (b : ℝ) (G : ℝ → ℝ → E) (x v : ℝ) :=
  (region b).indicator (Function.uncurry G) (x,v)

lemma region_meas (b : ℝ) : MeasurableSet (region b) :=
  (isOpen_lt continuous_const continuous_snd).measurableSet.inter
    ((isOpen_lt continuous_snd continuous_fst).measurableSet.inter
      (isOpen_lt continuous_fst continuous_const).measurableSet)

omit [NormedSpace ℝ E] [CompleteSpace E] in
lemma box_x (G : ℝ → ℝ → E) (hx : x ∈ Ioo 0 b) :
    box b G x = (Ioo 0 x).indicator (G x) := by
  funext v
  simp [box,region,indicator,hx.2]

omit [NormedSpace ℝ E] [CompleteSpace E] in
lemma box_v (G : ℝ → ℝ → E) (hv : v ∈ Ioo 0 b) :
    (fun x => box b G x v) = (Ioo v b).indicator (fun x => G x v) := by
  funext x
  simp [box,region,indicator,hv.1]

omit [CompleteSpace E] in
lemma integral_open (h : a ≤ b) (f : ℝ → E) :
    (∫ y in a..b, f y) = ∫ y in Ioo a b, f y := by
  rw [intervalIntegral.integral_of_le h,integral_Ioc_eq_integral_Ioo]

omit [NormedSpace ℝ E] [CompleteSpace E] in
lemma box_int (hc : ContinuousOn (Function.uncurry G) (region b))
    (hi : ∀ x ∈ Ioo 0 b, IntervalIntegrable (G x) volume 0 x)
    (hb : ∀ x ∈ Ioo 0 b, (∫ v in (0:ℝ)..x, ‖G x v‖) ≤ B) :
    Integrable (Function.uncurry (box b G))
      ((volume.restrict (Ioo 0 b)).prod (volume.restrict (Ioo 0 b))) := by
  let μ := volume.restrict (Ioo 0 b)
  have hm : AEStronglyMeasurable (Function.uncurry (box b G)) (μ.prod μ) :=
    (aestronglyMeasurable_indicator_iff (region_meas b)).mpr
      (hc.aestronglyMeasurable (region_meas b))
  apply (integrable_prod_iff hm).mpr
  refine ⟨(ae_restrict_mem measurableSet_Ioo).mono fun x hx => ?_,?_⟩
  · change Integrable (box b G x) μ
    rw [box_x G hx,integrable_indicator_iff measurableSet_Ioo]
    unfold IntegrableOn μ
    rw [Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hx.2.le)]
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le).mp (hi x hx)
  apply (integrable_const B).mono' hm.norm.integral_prod_right'
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  change ‖∫ v in Ioo (0:ℝ) b, ‖box b G x v‖‖ ≤ B
  rw [box_x G hx,Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  simp_rw [norm_indicator_eq_indicator_norm]
  rw [integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hx.2.le),← integral_open hx.1.le]
  exact hb x hx

lemma triangle_ftc (hb : 0 ≤ b) (hc : ContinuousOn (Function.uncurry G) (region b))
    (hi : ∀ x ∈ Ioo 0 b, IntervalIntegrable (G x) volume 0 x)
    (hn : ∀ x ∈ Ioo 0 b, (∫ v in (0:ℝ)..x, ‖G x v‖) ≤ B)
    (hf : ∀ v ∈ Ioo 0 b, ContinuousOn (fun x => F x v) (Icc v b))
    (hd : ∀ v ∈ Ioo 0 b, ∀ x ∈ Ioo v b, HasDerivAt (fun y => F y v) (G x v) x) :
    (∫ x in (0:ℝ)..b, ∫ v in (0:ℝ)..x, G x v) =
      ∫ v in (0:ℝ)..b, F b v - F v v := by
  have h := box_int hc hi hn
  rw [integral_open hb, integral_open hb]
  apply Eq.trans _ ((integral_integral_swap (f := box b G) h).trans _)
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    dsimp only
    rw [box_x G hx,integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hx.2.le),integral_open hx.1.le]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo,h.prod_left_ae] with v hv hv'
  change Integrable (fun x => box b G x v) _ at hv'
  have hs : Ioo v b ⊆ Ioo (0:ℝ) b := Ioo_subset_Ioo_left hv.1.le
  rw [box_v G hv,integrable_indicator_iff measurableSet_Ioo,IntegrableOn,
    Measure.restrict_restrict_of_subset hs] at hv'
  rw [box_v G hv,integral_indicator measurableSet_Ioo,Measure.restrict_restrict_of_subset hs,
    ← integral_open hv.2.le]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hv.2.le (hf v hv) (hd v hv)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hv.2.le).mpr hv')

end EvenFlow
end DelayedHopf
