module

public import HopfSolutions.Proof.ArcDensity

/-! Probability measures for the double and triple inverse convolutions, including their endpoint conventions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


def arcMeasure := unit.withDensity (fun x => ENNReal.ofReal (edge 1 x))
abbrev Plane := ℝ × ℝ
def part (p : Plane) := 1-p.1-p.2
def density (p : Plane) := (2*π*Real.sqrt (p.1*p.2*part p))⁻¹
def dir := (unit.prod unit).withDensity (fun p => ENNReal.ofReal (density p))
def triangle := {p : Plane | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 0 ≤ part p}

lemma density_nn (p : Plane) : 0 ≤ density p := by unfold density; positivity

lemma measurable_density : Measurable density := by unfold density part; fun_prop

lemma density_split {x : ℝ} (hx : 0 < x) (y : ℝ) :
    density (x,y) = root x*edge (1-x) y := by
  simp only [density,part,root,edge,mul_assoc x,Real.sqrt_mul hx.le]
  ring

lemma edge_out {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : x ∉ Ioo 0 a) : edge a x = 0 := by
  have hh : x*(a-x) ≤ 0 := by
    rcases le_or_gt x 0 with h|h
    · exact mul_nonpos_of_nonpos_of_nonneg h (by linarith)
    exact mul_nonpos_of_nonneg_of_nonpos h.le
      (sub_nonpos.mpr (le_of_not_gt fun t => hx ⟨h,t⟩))
  simp [edge,Real.sqrt_eq_zero_of_nonpos hh]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma density_inner {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (f : ℝ → E) :
    (∫ y, density (x,y) • f y ∂unit) = ∫ y in (0:ℝ)..(1-x), density (x,y) • f y := by
  have h := sub_pos.mpr hx.2
  have hv (y) (hy : y ∉ Ioo 0 (1-x)) : density (x,y) • f y = 0 := by
    rw [density_split hx.1,edge_out h hy,mul_zero,zero_smul]
  have hs : Ioo 0 (1-x) ⊆ Ioo 0 1 := Ioo_subset_Ioo_right (by linarith [hx.1])
  rw [intervalIntegral.integral_of_le h.le,integral_Ioc_eq_integral_Ioo,unit,
    setIntegral_eq_integral_of_forall_compl_eq_zero hv,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => hv y (mt (@hs y) hy))]

lemma density_unit {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    (∫ y, density (x,y) ∂unit) = root x := by
  have h := density_inner hx (fun _ => (1:ℝ))
  simp only [smul_eq_mul,mul_one] at h
  rw [h]
  simp_rw [density_split hx.1]
  rw [intervalIntegral.integral_const_mul,edge_integral (sub_pos.mpr hx.2),mul_one]

lemma density_int : Integrable density (unit.prod unit) := by
  apply (integrable_prod_iff measurable_density.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [unit_mem] with x hx
    by_contra hc
    have hr : 0 < root x := by have := hx.1; unfold root; positivity
    exact hr.ne' ((density_unit hx).symm.trans (integral_undef hc))
  apply root_int.congr
  filter_upwards [unit_mem] with x hx
  simp_rw [Real.norm_of_nonneg (density_nn _)]
  exact (density_unit hx).symm

lemma arcsine (f : ℝ → E) :
    (∫ x, f x ∂arcMeasure) = ∫ x in (0:ℝ)..1, edge 1 x • f x := by
  rw [arcMeasure,integral_withDensity_eq_integral_toReal_smul
    (by unfold edge; fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),integral_unit]
  simp_rw [ENNReal.toReal_ofReal (edge_nn ..)]

lemma dir_integral (f : Plane → E) :
    (∫ p, f p ∂dir) = ∫ p, density p • f p ∂unit.prod unit := by
  rw [dir,integral_withDensity_eq_integral_toReal_smul
    measurable_density.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (density_nn _)]

lemma prob_of_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (h : (∫ _x, (1:ℝ) ∂μ) = 1) : IsProbabilityMeasure μ := by
  rw [integral_const,smul_eq_mul,mul_one,Measure.real,ENNReal.toReal_eq_one_iff] at h
  exact ⟨h⟩

instance arc_prob : IsProbabilityMeasure arcMeasure := by
  apply prob_of_one
  rw [arcsine]
  simpa using edge_integral zero_lt_one

instance dir_prob : IsProbabilityMeasure dir := by
  apply prob_of_one
  rw [dir_integral]
  simp only [smul_eq_mul,mul_one,integral_prod density density_int]
  exact (integral_congr_ae (unit_mem.mono (fun _ hx => density_unit hx))).trans root_integral

lemma arc_mem : ∀ᵐ x ∂arcMeasure, x ∈ Icc (0:ℝ) 1 := by
  rw [arcMeasure,ae_withDensity_iff (by unfold edge; fun_prop)]
  exact unit_mem.mono fun _ h _ => Ioo_subset_Icc_self h

lemma dir_mem : ∀ᵐ p ∂dir, p ∈ triangle := by
  rw [dir,ae_withDensity_iff measurable_density.ennreal_ofReal]
  have hs : ∀ᵐ p ∂unit.prod unit, p ∈ (Ioo (0:ℝ) 1) ×ˢ (Ioo (0:ℝ) 1) := by
    rw [unit,Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  filter_upwards [hs] with p hp h
  refine ⟨hp.1.1.le,hp.2.1.le,?_⟩
  by_contra! hx
  have hh := mul_nonpos_of_nonneg_of_nonpos (mul_pos hp.1.1 hp.2.1).le hx.le
  simp [density,Real.sqrt_eq_zero_of_nonpos hh] at h

end Arc
end DelayedHopf
