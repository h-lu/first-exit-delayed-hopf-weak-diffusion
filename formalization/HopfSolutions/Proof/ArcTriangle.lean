module

public import HopfSolutions.Proof.ArcMeasure

/-! The triangular integral, coordinate symmetries and the square-law marginals of the Dirichlet distribution. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Plane → E} {g : ℝ → E} {p : Plane}

lemma coords (hp : p ∈ triangle) :
    p.1 ∈ Icc (0:ℝ) 1 ∧ p.2 ∈ Icc (0:ℝ) 1 ∧ part p ∈ Icc (0:ℝ) 1 := by
  obtain ⟨hx,hy,hz⟩ := hp
  unfold part at *
  exact ⟨⟨hx,by linarith⟩,⟨hy,by linarith⟩,hz,by linarith⟩

lemma triangle_compact : IsCompact triangle := by
  apply (isCompact_Icc.prod (isCompact_Icc (a := 0) (b := 1))).of_isClosed_subset
    (s := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)
  · exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_const (show Continuous part by unfold part; fun_prop)))
  exact fun _ hp => ⟨(coords hp).1,(coords hp).2.1⟩

omit [NormedSpace ℝ E] in
lemma dir_int (hf : ContinuousOn f triangle) : Integrable f dir := by
  have hh := (hf.integrableOn_compact (μ := dir) triangle_compact).integrable
  rwa [Measure.restrict_eq_self_of_ae_mem dir_mem] at hh

omit [NormedSpace ℝ E] in
lemma arc_int (hg : ContinuousOn g (Icc (0:ℝ) 1)) : Integrable g arcMeasure := by
  have hh := (hg.integrableOn_compact (μ := arcMeasure) isCompact_Icc).integrable
  rwa [Measure.restrict_eq_self_of_ae_mem arc_mem] at hh

lemma weighted_int (hf : ContinuousOn f triangle) :
    Integrable (fun p => density p • f p) (unit.prod unit) := by
  have h := dir_int hf
  rw [dir,integrable_withDensity_iff_integrable_smul' measurable_density.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h
  simpa only [ENNReal.toReal_ofReal (density_nn _)] using h

lemma dir_eq (hf : ContinuousOn f triangle) :
    (∫ p, f p ∂dir) = ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1-x, density (x,y) • f (x,y) := by
  rw [dir_integral,integral_prod _ (weighted_int hf),integral_unit]
  exact integral_congr_ae (unit_mem.mono fun x hx => density_inner hx (fun y => f (x,y)))

variable [CompleteSpace E]

lemma first_law (hg : ContinuousOn g (Icc (0:ℝ) 1)) :
    (∫ p, g p.1 ∂dir) = ∫ t, g (t^2) ∂unit := by
  have hf : ContinuousOn (fun p : Plane => g p.1) triangle :=
    hg.comp continuous_fst.continuousOn (fun _ hp => (coords hp).1)
  rw [dir_integral,integral_prod _ (weighted_int hf),← square_integral]
  apply integral_congr_ae
  filter_upwards [unit_mem] with x hx
  rw [integral_smul_const,density_unit hx]

lemma second_law (hg : ContinuousOn g (Icc (0:ℝ) 1)) :
    (∫ p, g p.2 ∂dir) = ∫ t, g (t^2) ∂unit := by
  have hf : ContinuousOn (fun p : Plane => g p.2) triangle :=
    hg.comp continuous_snd.continuousOn (fun _ hp => (coords hp).2.1)
  rw [dir_integral,integral_prod _ (weighted_int hf),← square_integral]
  rw [integral_integral_swap (f := fun x y => density (x,y) • g y) (weighted_int hf)]
  apply integral_congr_ae
  filter_upwards [unit_mem] with x hx
  have h (y : ℝ) : density (y,x) = density (x,y) := by
    simp only [density,part]
    rw [mul_comm y x,sub_right_comm]
  simp_rw [h]
  rw [integral_smul_const,density_unit hx]

lemma third_law (hg : ContinuousOn g (Icc (0:ℝ) 1)) :
    (∫ p, g (part p) ∂dir) = ∫ t, g (t^2) ∂unit := by
  have hf : ContinuousOn (fun p : Plane => g (part p)) triangle :=
    hg.comp (by unfold part; fun_prop) (fun _ hp => (coords hp).2.2)
  have hv : ContinuousOn (fun p : Plane => g p.2) triangle :=
    hg.comp continuous_snd.continuousOn (fun _ hp => (coords hp).2.1)
  rw [← second_law hg,dir_eq hf,dir_eq hv]
  apply intervalIntegral.integral_congr
  intro x _
  have h (y : ℝ) : density (x,1-x-y) = density (x,y) := by
    simp only [density,part,sub_sub_cancel]
    rw [mul_right_comm x]
  have hu := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1-x)
    (fun y : ℝ => density (x,y) • g y) (1-x)
  simp only [h,sub_self,sub_zero] at hu
  exact hu

end Arc
end DelayedHopf
