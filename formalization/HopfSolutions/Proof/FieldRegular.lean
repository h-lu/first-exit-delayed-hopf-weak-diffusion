module

public import HopfSolutions.Proof.FieldNormalized

/-! Uniform control of the normalized polynomial on bounded phases and amplitude sets. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Field

open Branch Taylor Carrier

variable {a : Data} {η χ χ₀ r R K B C H θ δ ε R₀ : ℝ} {t z w e : ℂ}
variable {i : Channel} {j : Side} {Y X : Space} {A : Waves} {W : Space → Factors}
variable {u v h b D : Quad} {y : ℝ} {f g : ℝ → ℂ} {n m : ℕ}

lemma cont_coeff (i : Channel) : Continuous i.coeff := by
  cases i <;> simp [Channel.coeff] <;> fun_prop

lemma analytic_defect {U : ℂ → Quad} {V Z : ℂ → ℂ} (hu : ∀ i j, AnalyticAt ℂ (fun w => U w i j) t)
    (he : AnalyticAt ℂ V t) (hz : AnalyticAt ℂ Z t)
    (a : Data) (χ : ℝ) (v : Quad) (i j) :
    AnalyticAt ℂ (fun w => defect a χ (U w) v (V w) (Z w) i j) t := by
  simp only [defect,Jerror,slope,tri,quint,G,pair,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  fun_prop

lemma correction_cont (a : Data) : Continuous (correctorVector a) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  apply (cont_coeff i).comp (f := correction a)
  unfold correction resonant third beta gammaShift
  fun_prop (disch := positivity)

lemma defect_cont (a : Data) :
    Continuous (fun p : ℝ × Quad × ℂ × ℂ =>
      defect a p.1 p.2.1 (correctorVector a p.1) p.2.2.1 p.2.2.2) := by
  have h := correction_cont a
  have hc := cont_coeff
  have hb : Continuous beta := by unfold beta; fun_prop
  have ht : Continuous (third a) := by unfold third; fun_prop
  have hq (i : Channel) (j : Side) : Continuous
      (fun x : ℝ × Quad × ℂ × ℂ => correctorVector a x.1 i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp (h.comp continuous_fst))
  have hg : Continuous (gammaShift a) := by unfold gammaShift; fun_prop (disch := positivity)
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [defect,Jerror,slope,tri,quint,G,pair,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  fun_prop

lemma compact_bound (a : Data) (χ₀ : ℝ) :
    ∃ C > (0:ℝ), ∀ χ, |χ| ≤ χ₀ → ∀ u : Quad, ‖u-1‖ ≤ 12 →
      ∀ e z : ℂ, ‖e‖ ≤ 12 → ‖z‖ ≤ 12 → ∀ i j,
        ‖defect a χ u (correctorVector a χ) e z i j‖ ≤ C := by
  let S := Icc (-χ₀) χ₀ ×ˢ Metric.closedBall (1:Quad) 12 ×ˢ
    Metric.closedBall (0:ℂ) 12 ×ˢ Metric.closedBall (0:ℂ) 12
  have hs : IsCompact S := isCompact_Icc.prod ((isCompact_closedBall ..).prod
    ((isCompact_closedBall ..).prod (isCompact_closedBall ..)))
  obtain ⟨C,hC⟩ := hs.bddAbove_image (defect_cont a).norm.continuousOn
  refine ⟨max 1 C,lt_max_of_lt_left zero_lt_one,?_⟩
  intro χ hc u hu e z he hz i j
  have hm : (χ,u,e,z) ∈ S :=
    ⟨abs_le.mp hc,by simpa [Metric.mem_closedBall,dist_eq_norm],
      by simpa [Metric.mem_closedBall],by simpa [Metric.mem_closedBall]⟩
  have hh : ‖defect a χ u (correctorVector a χ) e z‖ ≤ C := hC ⟨_,hm,rfl⟩
  exact (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans (hh.trans (le_max_right ..)))


lemma residual_control (a : Data) (χ₀ : ℝ) :
    ∃ C > (0:ℝ), ∀ χ, |χ| ≤ χ₀ → ∀ L ∈ Ioc (0:ℝ) 6, ∀ u : Quad, ‖u-1‖ ≤ L →
      ∀ e z : ℂ, ‖e‖ ≤ L → ‖z‖ ≤ L → ∀ i j,
        ‖defect a χ u (correctorVector a χ) e z i j‖ ≤ C*L := by
  obtain ⟨C,hC,h⟩ := compact_bound a χ₀
  refine ⟨C/6,by positivity,?_⟩
  intro χ hc L hL u hu e z he hz i j
  let U (w : ℂ) := (1:Quad) + (w/L) • (u-1)
  let f (w : ℂ) := defect a χ (U w) (correctorVector a χ) (w/L*e) (w/L*z) i j
  have ha (w : ℂ) : AnalyticAt ℂ f w := by
    exact analytic_defect (U := U) (V := fun w => w/L*e) (Z := fun w => w/L*z)
      (fun k l => by simp only [U,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; fun_prop)
      (by fun_prop) (by fun_prop) a χ _ i j
  have hp := hL.1
  have hb (w : ℂ) (hw : ‖w‖ ≤ 12) : ‖f w‖ ≤ C := by
    have hm : ‖w/L‖*L = ‖w‖ := by
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le,div_mul_cancel₀ _ hp.ne']
    apply h _ hc
    · unfold U
      rw [add_sub_cancel_left,norm_smul]
      exact (mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans (hm.le.trans hw)
    · rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans (hm.le.trans hw)
    · rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans (hm.le.trans hw)
  have hd (w) (hw : w ∈ Metric.closedBall (0:ℂ) 6) : ‖deriv f w‖ ≤ C/6 := by
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num)
      (DifferentiableOn.diffContOnCl_ball (U := univ)
        (fun v _ => (ha v).differentiableAt.differentiableWithinAt) (subset_univ _))
    intro v hv
    apply hb
    have hx := norm_le_norm_sub_add v w
    rw [Metric.mem_closedBall,dist_zero_right] at hw
    rw [Metric.mem_sphere,dist_eq_norm] at hv
    linarith
  have hq := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun w _ => (ha w).differentiableAt) hd (convex_closedBall ..)
    (Metric.mem_closedBall_self (by norm_num))
    (show (L:ℂ) ∈ Metric.closedBall (0:ℂ) 6 from by
      simpa [Metric.mem_closedBall,abs_of_pos hp] using hL.2)
  have h₀ : f 0 = 0 := by simp [f,U,defect_origin (corrector_valid a χ)]
  have hu' : U L = u := by simp [U,Complex.ofReal_ne_zero.mpr hp.ne']
  rw [h₀,sub_zero,sub_zero,Complex.norm_real,Real.norm_of_nonneg hp.le] at hq
  unfold f at hq
  rw [hu',div_self (Complex.ofReal_ne_zero.mpr hp.ne'),one_mul,one_mul] at hq
  exact hq

end Field
end DelayedHopf
