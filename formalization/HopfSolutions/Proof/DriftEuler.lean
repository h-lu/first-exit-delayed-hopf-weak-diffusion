module

public import HopfSolutions.Proof.DriftDilation

/-! Solving the approximate dilation equation at the three relevant exponents. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Drift

open Bromwich
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {x y v t s r α ν B C D L K : ℝ} {w b c z : ℂ} {n : ℤ}
variable {P Q R S : Spectrum} {f g : ℝ → ℂ} {F G : ℝ → E}

lemma sq_lim : Tendsto (fun y : ℝ => y^2) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0)
      ((show Tendsto (fun y : ℝ => y) (𝓝 0) (𝓝 0) from tendsto_id).pow 2))
  filter_upwards [small] with y hy
  exact pow_pos hy.1 _

lemma pow_sq (hy : 0 < y) : Arc.pow7 (y^2) = y^(7/2:ℝ) := by
  unfold Arc.pow7
  rw [← Real.rpow_natCast_mul hy.le]; norm_num

lemma ratio_limit (h : ContinuousOn f (Icc 0 1)) (hν : ν ≤ 3) (he : Err (res ν f)) :
    ∃ c : ℂ, Tendsto (ratio ν f) (𝓝[>] 0) (𝓝 c) ∧ ∃ B ≥ (0:ℝ),
      ∀ᶠ y in 𝓝[>] (0:ℝ), ‖ratio ν f y-c‖ ≤ B*y^(7/2-ν+1) := by
  obtain ⟨B,hB,hE⟩ := he
  have hd : ∀ᶠ y in 𝓝[>] (0:ℝ), HasDerivAt (ratio ν f) (y^(-ν) • res ν f (y^2)) y ∧
      ‖y^(-ν) • res ν f (y^2)‖ ≤ B*y^(7/2-ν) := by
    filter_upwards [small,sq_lim.eventually hE] with y hy hh
    refine ⟨ratio_deriv h hy ν,?_⟩
    have hp := Real.rpow_nonneg hy.1.le (-ν)
    rw [norm_smul,Real.norm_of_nonneg hp]
    refine (mul_le_mul_of_nonneg_left hh hp).trans_eq ?_
    rw [pow_sq hy.1,sub_eq_add_neg,Real.rpow_add hy.1]
    ring
  obtain ⟨c,hc,hc'⟩ := primitive_limit (by linarith : 0 ≤ 7/2-ν) hB hd
  exact ⟨c,hc,B,hB,hc'⟩

lemma mean_zero (h : ContinuousOn f (Icc 0 1)) (h₀ : f 0 = 0) :
    Tendsto (mean f) (𝓝[>] 0) (𝓝 0) := by
  have hl : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    conv_rhs => rw [← h₀]
    apply (h 0 ⟨le_rfl,zero_le_one⟩).tendsto.mono_left
    exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (mem_of_superset small Ioo_subset_Icc_self))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hU⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((Metric.tendsto_nhds.mp hl) (ε/2) (half_pos hε))
  filter_upwards [small,Ioo_mem_nhdsGT hδ] with x hx hx'
  rw [dist_zero_right]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  unfold mean
  refine (norm_integral_le_of_norm_le_const (C := ε/2) ?_).trans_eq (by simp)
  filter_upwards [Arc.unit_mem] with t ht
  have ht' : t^2*x ∈ Ioo 0 δ :=
    ⟨mul_pos (pow_pos ht.1 _) hx.1,(scale_span (sq_span (Ioo_subset_Icc_self ht))
      hx.1.le).2.trans_lt hx'.2⟩
  simpa only [dist_zero_right] using (show dist (f (t^2*x)) 0 < ε/2 from hU ht').le

lemma ratio_zero (h : ContinuousOn f (Icc 0 1)) (h₀ : f 0 = 0) (hν : ν ≤ 1) :
    Tendsto (ratio ν f) (𝓝[>] 0) (𝓝 0) := by
  have hd : Tendsto (fun y : ℝ => y^(1-ν)) (𝓝[>] 0) (𝓝 ((0:ℝ)^(1-ν))) :=
    (Real.continuous_rpow_const (sub_nonneg.mpr hν)).continuousAt.continuousWithinAt
  have hh := hd.smul ((mean_zero h h₀).comp sq_lim)
  rw [smul_zero] at hh
  exact hh.congr' (small.mono fun _ hy => (ratio_eq hy.1 ν f).symm)

end Drift
end DelayedHopf
