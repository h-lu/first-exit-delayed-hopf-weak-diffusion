module

public import HopfSolutions.Proof.ArcPower

/-! Exponential weights for the full time interval allow a single global uniqueness estimate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


variable {w : ℂ} {i : Side} {A : Spectrum} {x K L : ℝ}

lemma origin_value (h : OddOrigin w (channel w i) A) : A 0 = e := by
  apply ext; intro n; rw [h.1,e,twin_apply one_pos]

lemma power_bound (h : OddOrigin w (channel w i) A)
    (hp : ∀ x ∈ Icc (0:ℝ) 1, Kind 1 (A x)) (hc : ContinuousOn A (Icc 0 1)) :
    ∃ D ≥ 0, ∀ x ∈ Icc (0:ℝ) 1, ‖A x-origin w i x‖ ≤ D*pow7 x := by
  obtain ⟨D,hD,hd⟩ := power_near h hp
  obtain ⟨δ,hδ,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hd
  change 0 < δ at hδ
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.sub (origin_cont w i).continuousOn)
  have hpδ : 0 < pow7 δ := Real.rpow_pos_of_pos hδ _
  refine ⟨max D (M/pow7 δ),le_max_of_le_left hD,fun x hx => ?_⟩
  rcases eq_or_lt_of_le hx.1 with he|he
  · subst x
    simp [origin_value h,origin_zero,pow7,Real.zero_rpow (by norm_num : (7/4:ℝ) ≠ 0)]
  rcases lt_or_ge x δ with hlt|hge
  · exact (show ‖A x-origin w i x‖ ≤ D*pow7 x from hh ⟨he,hlt⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (pow7_nn hx.1))
  apply (hM x hx).trans
  apply ((div_le_iff₀ hpδ).mp (le_max_right D (M/pow7 δ))).trans
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ.le hge (by norm_num : (0:ℝ) ≤ 7/4))
    (le_max_of_le_left hD)

def Growth (K : ℝ) (A : Spectrum) :=
  ∀ x ∈ Icc (0:ℝ) 1, ‖A x‖ ≤ 2.1 * Real.exp (K*x)

lemma Growth.mono (h : Growth K A) (hk : K ≤ L) : Growth L A := by
  intro x hx
  exact (h x hx).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk hx.1)) (by norm_num))

lemma growth_of_origin (h : A 0 = e) (hc : ContinuousOn A (Icc 0 1)) :
    ∃ K ≥ 0, Growth K A := by
  have h₀ : Tendsto (fun x => ‖A x‖) (𝓝[>] (0:ℝ)) (𝓝 ‖A 0‖) := by
    apply (hc.norm 0 ⟨le_rfl,zero_le_one⟩).tendsto.mono_left
    exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (mem_of_superset (Ioo_mem_nhdsGT one_pos) Ioo_subset_Icc_self))
  rw [h,e_norm] at h₀
  obtain ⟨δ,hδ,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (h₀.eventually (gt_mem_nhds (by norm_num : (2:ℝ) < 2.1)))
  change 0 < δ at hδ
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let K := max 0 (M/δ)
  have hK : 0 ≤ K := le_max_left ..
  refine ⟨K,hK,fun x hx => ?_⟩
  rcases eq_or_lt_of_le hx.1 with he|he
  · subst x; norm_num [h,e_norm]
  rcases lt_or_ge x δ with hlt|hge
  · have ht : ‖A x‖ < 2.1 := hs ⟨he,hlt⟩
    exact ht.le.trans (le_mul_of_one_le_right (by norm_num)
      (Real.one_le_exp_iff.mpr (mul_nonneg hK hx.1)))
  have hm : M ≤ K*x := ((div_le_iff₀ hδ).mp (le_max_right 0 (M/δ))).trans
    (mul_le_mul_of_nonneg_left hge hK)
  linarith only [hM x hx,hm,Real.add_one_le_exp (K*x),Real.exp_pos (K*x)]

def weight (K x : ℝ) := pow7 x * Real.exp (K*x)
lemma weight_nn (K : ℝ) (hx : 0 ≤ x) : 0 ≤ weight K x :=
  mul_nonneg (pow7_nn hx) (Real.exp_pos _).le
lemma pow7_le (hK : 0 ≤ K) (hx : 0 ≤ x) : pow7 x ≤ weight K x :=
  le_mul_of_one_le_right (pow7_nn hx) (Real.one_le_exp_iff.mpr (mul_nonneg hK hx))

end Arc
end DelayedHopf
