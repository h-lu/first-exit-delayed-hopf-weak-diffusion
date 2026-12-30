module

public import HopfSolutions.Proof.HeatStrong

/-! Local uniqueness on an arbitrary initial subinterval of the frozen physical window. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Iteration


open Heat
variable {a : Data} {η e K : ℝ} {β : ℂ} {u v : Trajectory}

structure Prefix (a : Data) (η : ℝ) (β : ℂ) (e : ℝ) (u : Trajectory) : Prop where
  cont : ContinuousOn u (Icc (-a.T) e)
  eqn : ∀ s ∈ Icc (-a.T) e, ∀ j : ℤ,
    fourierCoeff (u s) j = ∫ r in (-a.T)..s, drive a η β u j s r

lemma prefix_mild (he : e ∈ a.window) (h : Mild a η β u) : Prefix a η β e u :=
  ⟨h.1.mono (Icc_subset_Icc_right he.2),
    fun s hs j => (h.2.2 s (Icc_subset_Icc_right he.2 hs) j).2⟩

def hold (he : e ∈ a.window) (u : Trajectory) : Trajectory :=
  fun s => u (projIcc _ _ he.1 s)

lemma held (he : e ∈ a.window) (u : Trajectory) :
    EqOn (hold he u) u (Icc (-a.T) e) := by
  intro s hs
  rw [hold,projIcc_of_mem _ hs]

lemma Prefix.cont_hold (h : Prefix a η β e u) (he : e ∈ a.window) :
    Continuous (hold he u) := h.cont.domRestrict.comp continuous_projIcc

lemma Prefix.real_eq (ha : a.Valid) (hη : 0 < η) (he : e ∈ a.window)
    (hK : 0 < K) (hu : Prefix a η β e u) (hb : ∀ t ∈ Icc (-a.T) e, ‖u t‖ ≤ K) :
    EqOn u (Heat.apply a η (Heat.cut ha η β K ∘ hold he u)) (Icc (-a.T) e) := by
  obtain ⟨_,hl⟩ := cut_lip ha η β hK
  intro s hs
  have hs' : s ∈ a.window := Icc_subset_Icc_right he.2 hs
  apply synth_recover _ (mode_summable ha hη (hl.continuous.comp (hu.cont_hold he)) hs')
  ext1 j
  rw [hu.eqn _ hs,mode]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le hs.1] at hr
  have hr' : r ∈ Icc (-a.T) e := Icc_subset_Icc_right hs.2 hr
  simp only [drive,Function.comp_apply,Heat.cut]
  rw [held he u hr',clip_id hK (hb _ hr'),reaction_coeff,mul_div_assoc']
  push_cast
  rfl

lemma prefix_unique (ha : a.Valid) (hη : 0 < η) (he : e ∈ a.window)
    (hu : Prefix a η β e u) (hv : Prefix a η β e v) : EqOn u v (Icc (-a.T) e) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.cont
  obtain ⟨N,hN⟩ := isCompact_Icc.exists_bound_of_continuousOn hv.cont
  let K := max 1 (max M N)
  have hk : 0 < K := lt_max_of_lt_left zero_lt_one
  have h₁ := hu.real_eq ha hη he hk (fun s h =>
    (hM s h).trans ((le_max_left ..).trans (le_max_right ..)))
  have h₂ := hv.real_eq ha hη he hk (fun s h =>
    (hN s h).trans ((le_max_right ..).trans (le_max_right ..)))
  obtain ⟨C,hl⟩ := cut_lip ha η β hk
  have ht := (rho_zero ha).mul_const (C:ℝ)
  rw [zero_mul] at ht
  obtain ⟨k,hk',hq⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (ht.eventually_lt_const zero_lt_one)).exists
  let b := slope a η k
  let f := fun s => scale b s * ‖u s-v s‖
  have hf : ContinuousOn f (Icc (-a.T) e) :=
    (show Continuous (scale b) by unfold scale; fun_prop).continuousOn.mul
      (hu.cont.sub hv.cont).norm
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr he.1) hf
  let H := Heat.cut ha η β K
  let U := H ∘ hold he u
  let V := H ∘ hold he v
  have hB (r : ℝ) (hr : r ∈ a.window) : scale b r * ‖(U-V) r‖ ≤ (C:ℝ)*f s := by
    let t := projIcc _ _ he.1 r
    have ht' : (t:ℝ) ≤ r := max_le hr.1 (min_le_right ..)
    have hL := hl.dist_le_mul (u t) (v t)
    rw [dist_eq_norm,dist_eq_norm] at hL
    apply (mul_le_mul (scale_anti ha hη hk' ht') hL (norm_nonneg _) (scale_pos ..).le).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hm t.property) C.coe_nonneg
  have h₃ : f s ≤ (∑' j, rho a k j)*(C:ℝ)*f s := by
    have hs' : s ∈ a.window := Icc_subset_Icc_right he.2 hs
    unfold f
    conv_lhs => rw [h₁ hs,h₂ hs]
    rw [apply_sub ha hη (hl.continuous.comp (hu.cont_hold he))
      (hl.continuous.comp (hv.cont_hold he)) hs',mul_assoc]
    exact apply_weight ha hη hk' hs' hB
  have hz : f s ≤ 0 := by
    by_contra! hp
    exact (not_lt.mpr h₃) (mul_lt_of_lt_one_left hp hq)
  intro t ht'
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right
    ((hm ht').trans hz) (scale_pos b t)))

end Iteration
end DelayedHopf
