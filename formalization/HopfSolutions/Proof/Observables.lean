module

public import HopfSolutions.Proof.Polynomials

/-! Continuity and stability of the two experimental observables. The RMS uses normalized Haar throughout. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf


instance dxProbability : IsProbabilityMeasure dx := by unfold dx; infer_instance

lemma space_integrable {E : Type*} [NormedAddCommGroup E] {f : Space → E} (hf : Continuous f) :
    Integrable f dx := hf.integrable_of_hasCompactSupport (.of_compactSpace _)

def rmsMap : Profile →L[ℂ] Lp ℂ 2 dx := ContinuousMap.toLp 2 dx ℂ

lemma rmsMap_sq (u : Profile) :
    ‖rmsMap u‖ ^ 2 = ∫ X, ‖u X‖ ^ 2 ∂dx := by
  rw [@norm_sq_eq_re_inner ℂ, rmsMap, MeasureTheory.ContinuousMap.inner_toLp]
  have hi : Integrable (fun x => u x * conj (u x)) dx :=
    space_integrable (u.continuous.mul (continuous_star.comp u.continuous))
  rw [← integral_re hi]
  exact integral_congr_ae (Eventually.of_forall fun X => by
    change RCLike.re (u X * conj (u X)) = ‖u X‖ ^ 2
    rw [← RCLike.inner_apply, ← @norm_sq_eq_re_inner ℂ])

lemma rmsMap_le (u : Profile) : ‖rmsMap u‖ ≤ ‖u‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [rmsMap_sq]
  have hh := integral_mono (space_integrable (u.continuous.norm.pow 2))
    (integrable_const (μ := dx) (‖u‖ ^ 2))
    (fun X => pow_le_pow_left₀ (norm_nonneg _) (u.norm_coe_le_norm X) 2)
  simpa using hh

def obs (j : Observer) (p : Profile) :=
  match j with
  | .peak => ‖p‖
  | .rms => ‖rmsMap p‖

lemma observe_eq (j : Observer) (u : Trajectory) (s : ℝ) : observe j u s = obs j (u s) := by
  cases j with
  | peak => rfl
  | rms => rw [observe,energy,← rmsMap_sq,Real.sqrt_sq (norm_nonneg _),obs]

lemma obs_le (j : Observer) (p : Profile) : obs j p ≤ ‖p‖ := by
  cases j
  · exact le_rfl
  · exact rmsMap_le p

lemma obs_nonneg (j : Observer) (p : Profile) : 0 ≤ obs j p := by
  cases j <;> exact norm_nonneg _

lemma obs_dist (j : Observer) (u v : Profile) : |obs j u - obs j v| ≤ ‖u - v‖ := by
  cases j with
  | peak => exact abs_norm_sub_norm_le _ _
  | rms =>
    rw [obs,obs]
    exact (abs_norm_sub_norm_le _ _).trans (by rw [← map_sub]; exact rmsMap_le _)

lemma obs_close (j : Observer) {u v : Profile} {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ X, ‖u X - v X‖ ≤ d) : |obs j u - obs j v| ≤ d :=
  (obs_dist j u v).trans ((ContinuousMap.norm_le _ hd).mpr h)

lemma obs_continuous (j : Observer) : Continuous (obs j) := by
  cases j
  · exact continuous_norm
  · exact rmsMap.continuous.norm

lemma observe_continuous {u : Trajectory} {I : Set ℝ} (j : Observer) (hu : ContinuousOn u I) :
    ContinuousOn (observe j u) I := by
  rw [show observe j u = obs j ∘ u by ext1 s; exact observe_eq j u s]
  exact (obs_continuous j).comp_continuousOn hu

lemma obs_scale (j : Observer) (u : Profile) (z : ℂ) : obs j (z • u) = ‖z‖ * obs j u := by
  cases j with
  | peak => exact norm_smul _ _
  | rms => rw [obs,obs,map_smul,norm_smul]

lemma parseval_profile (u : Profile) :
    HasSum (fun j => ‖fourierCoeff u j‖ ^ 2) (∫ X, ‖u X‖ ^ 2 ∂dx) := by
  have ht := hasSum_sq_fourierCoeff (rmsMap u)
  have he : (rmsMap u : Space → ℂ) =ᵐ[AddCircle.haarAddCircle] (u : Space → ℂ) :=
    ContinuousMap.coeFn_toLp _ u
  erw [fourierCoeff_congr_ae he] at ht
  convert ht using 1
  apply integral_congr_ae
  filter_upwards [he] with X hX
  exact congrArg (fun z : ℂ => ‖z‖ ^ 2) hX.symm

namespace Band

lemma poly_mass (I : Finset ℤ) (c : ℤ → ℂ) :
    (∫ X, ‖poly I c X‖ ^ 2 ∂dx) = ∑ j ∈ I, ‖c j‖ ^ 2 := by
  let u : Profile := ⟨poly I c, poly_cont I c⟩
  have hf : fourierCoeff u = restrict I c :=
    fourierCoeff_eq_of_hasSum fun X => (poly_hasSum I c X).congr_fun fun j => mul_comm _ _
  have hs := parseval_profile u
  rw [hf] at hs
  apply hs.unique
  have h : ∀ j ∉ I, ‖restrict I c j‖ ^ 2 = 0 := by
    intro j hj; simp [restrict,hj]
  convert (hasSum_sum_of_ne_finset_zero h : HasSum _ _) using 1
  exact Finset.sum_congr rfl fun i hi => by simp [restrict,hi]

def recombine (a : Data) (η : ℝ) (c : ℤ → ℂ) : Profile :=
  ⟨join (N a η) (pair a η c), join_cont _ (pair_cont a η c)⟩

lemma rms_pair (a : Data) (η : ℝ) (c : ℤ → ℂ) :
    obs .rms (recombine a η c) = envelope .rms (pair a η c) := by
  let A := pair a η c
  have he : (∫ X, ‖recombine a η c X‖^2 ∂dx) =
      ∫ X, ‖A .plus X‖^2 + ‖A .minus X‖^2 ∂dx := by
    rw [integral_add (f := fun X => ‖A .plus X‖^2) (g := fun X => ‖A .minus X‖^2) (space_integrable ((pair_cont a η c .plus).norm.pow 2))
      (space_integrable ((pair_cont a η c .minus).norm.pow 2))]
    simp only [A,recombine,ContinuousMap.coe_mk,join_pair,poly_mass,pair,
      Side.sign,one_mul,neg_one_mul,sum_indices]
  rw [obs,envelope,← he,← rmsMap_sq,Real.sqrt_sq (norm_nonneg _)]

lemma rms_lower (a : Data) {η : ℝ} (hn : 0 < N a η) (c : ℤ → ℂ) :
    ‖c (N a η)‖ ≤ obs .rms (recombine a η c) := by
  apply le_of_sq_le_sq _ (obs_nonneg _ _)
  rw [obs,rmsMap_sq]
  simp only [recombine,ContinuousMap.coe_mk,join_pair,poly_mass]
  have hi : N a η ∈ indices a η :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0,zero_offset hn,add_zero _⟩)
  exact Finset.single_le_sum (f := fun i => ‖c i‖^2) (fun j _ => sq_nonneg _) hi

end Band
end DelayedHopf
