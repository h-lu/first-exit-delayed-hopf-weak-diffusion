module

public import HopfSolutions.Proof.HeatPath

/-! Radial cutoff in the norm of the entire continuous profile, preserving the convolution algebra. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Heat


variable {K : ℝ} {u v : Profile}

def factor (K : ℝ) (u : Profile) := K / max K ‖u‖

def clip (K : ℝ) (u : Profile) : Profile := factor K u • u

lemma factor_pos (hK : 0 < K) (u : Profile) : 0 < factor K u :=
  div_pos hK (hK.trans_le (le_max_left _ _))

lemma factor_le (hK : 0 < K) (u : Profile) : factor K u ≤ 1 :=
  (div_le_one (hK.trans_le (le_max_left _ _))).mpr (le_max_left _ _)

lemma clip_norm (hK : 0 < K) (u : Profile) : ‖clip K u‖ ≤ K := by
  have hm := hK.trans_le (le_max_left K ‖u‖)
  rw [clip,norm_smul,Real.norm_of_nonneg (factor_pos hK _).le,factor,div_mul_eq_mul_div,
    div_le_iff₀ hm]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hK.le

lemma clip_id (hK : 0 < K) (h : ‖u‖ ≤ K) : clip K u = u := by
  rw [clip,factor,max_eq_left h,div_self hK.ne',one_smul]

lemma clip_ordered (hK : 0 < K) (h : ‖v‖ ≤ ‖u‖) :
    ‖clip K u - clip K v‖ ≤ 2 * ‖u-v‖ := by
  let d := max K ‖u‖
  let e := max K ‖v‖
  have hd : 0 < d := hK.trans_le (le_max_left _ _)
  have he : 0 < e := hK.trans_le (le_max_left _ _)
  have hde : e ≤ d := max_le_max le_rfl h
  have hsub : d-e ≤ ‖u-v‖ := by
    rw [sub_le_iff_le_add]
    apply max_le
    · exact (le_max_left _ _).trans (le_add_of_nonneg_left (norm_nonneg _))
    exact (sub_le_iff_le_add.mp (norm_sub_norm_le u v)).trans
      (add_le_add_right (le_max_right _ _) _)
  have hratio : factor K v - factor K u = factor K u * (d-e) / e := by
    change K/e-K/d = K/d*(d-e)/e
    field_simp
  rw [show clip K u - clip K v = factor K u • (u-v) - (factor K v-factor K u) • v by
        rw [smul_sub,sub_smul,clip,clip]; abel, two_mul ‖u-v‖]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Real.norm_of_nonneg (factor_pos hK _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (factor_le hK _)
  rw [norm_smul,hratio,Real.norm_of_nonneg (div_nonneg (mul_nonneg (factor_pos hK _).le
    (sub_nonneg.mpr hde)) he.le)]
  calc
    _ ≤ factor K u*(d-e)/e*e :=
      mul_le_mul_of_nonneg_left (le_max_right _ _)
        (div_nonneg (mul_nonneg (factor_pos hK _).le (sub_nonneg.mpr hde)) he.le)
    _ ≤ _ := by
      rw [div_mul_cancel₀ _ he.ne']
      exact (mul_le_of_le_one_left (sub_nonneg.mpr hde) (factor_le hK u)).trans hsub

lemma clip_diff (hK : 0 < K) (u v : Profile) : ‖clip K u - clip K v‖ ≤ 2 * ‖u-v‖ := by
  rcases le_total ‖v‖ ‖u‖ with h|h
  · exact clip_ordered hK h
  rw [norm_sub_rev,norm_sub_rev u v]
  exact clip_ordered hK h

lemma cubic_diff (hK : 0 < K) (hu : ‖u‖ ≤ K) (hv : ‖v‖ ≤ K) :
    ‖cubicProfile u - cubicProfile v‖ ≤ 3*K^2*‖u-v‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  have hu' := (u.norm_coe_le_norm x).trans hu
  have hv' := (v.norm_coe_le_norm x).trans hv
  have hsub : ‖u x-v x‖ ≤ ‖u-v‖ := (u-v).norm_coe_le_norm x
  have hd : |‖u x‖^2-‖v x‖^2| ≤ ‖u-v‖*(2*K) := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),mul_comm (‖u x‖+‖v x‖)]
    exact mul_le_mul ((abs_norm_sub_norm_le _ _).trans hsub) (by linarith)
      (by positivity) (norm_nonneg _)
  change ‖‖u x‖^2 • u x - ‖v x‖^2 • v x‖ ≤ _
  rw [show ‖u x‖^2 • u x - ‖v x‖^2 • v x =
    ‖u x‖^2 • (u x-v x) + (‖u x‖^2-‖v x‖^2) • v x by rw [smul_sub,sub_smul]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (sq_nonneg _),Real.norm_eq_abs]
  calc
    _ ≤ K^2*‖u-v‖ + (‖u-v‖*(2*K))*K := by gcongr
    _ = _ := by ring


variable {a : Data} {η : ℝ}

def source (a : Data) (ha : a.Valid) : Profile := ⟨forcing a,forcing_cont ha⟩

def reaction (ha : a.Valid) (η : ℝ) (b : ℂ) (u : Profile) : Profile :=
  (eps η : ℂ)⁻¹ • (b • cubicProfile u + (η:ℂ)^2 • source a ha)

def cut (ha : a.Valid) (η : ℝ) (b : ℂ) (K : ℝ) (u : Profile) : Profile :=
  reaction ha η b (clip K u)

lemma reaction_coeff (ha : a.Valid) (η : ℝ) (b : ℂ) (j : ℤ) (u : Profile) :
    coeff j (reaction ha η b u) =
      (b * coeff j (cubicProfile u) + (η:ℂ)^2 * fhat a j) / eps η := by
  have hf : coeff j (source a ha) = (fhat a j : ℂ) := congrFun (forcing_coeff ha) j
  rw [reaction,map_smul,map_add,map_smul,map_smul,hf,smul_eq_mul,smul_eq_mul,
    smul_eq_mul,div_eq_inv_mul]

open scoped NNReal

lemma cut_lip (ha : a.Valid) (η : ℝ) (b : ℂ) (hK : 0 < K) :
    ∃ C : ℝ≥0, LipschitzWith C (cut ha η b K) := by
  refine ⟨⟨‖(eps η : ℂ)⁻¹‖ * (‖b‖ * (3*K^2)) * 2,by positivity⟩,
    LipschitzWith.of_dist_le_mul fun u v => ?_⟩
  rw [dist_eq_norm,dist_eq_norm,cut,cut,reaction,reaction,← smul_sub,add_sub_add_right_eq_sub,
    ← smul_sub,norm_smul,norm_smul]
  change _ ≤ ‖(eps η : ℂ)⁻¹‖ * (‖b‖ * (3*K^2)) * 2 * ‖u-v‖
  simp only [mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (norm_nonneg _)
  refine (cubic_diff hK (clip_norm hK u) (clip_norm hK v)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (clip_diff hK u v)
    (sq_nonneg _)) (by positivity)

lemma cut_solve (ha : a.Valid) (hη : 0 < η) (b : ℂ) (hK : 0 < K) :
    ∃ u, Sol a η (cut ha η b K) u ∧ ∀ v, Sol a η (cut ha η b K) v → EqOn u v a.window := by
  obtain ⟨_,hl⟩ := cut_lip ha η b hK
  exact solve ha hη hl

end Heat
end DelayedHopf
