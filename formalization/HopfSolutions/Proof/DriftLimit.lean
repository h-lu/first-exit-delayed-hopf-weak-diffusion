module

public import HopfSolutions.Proof.DriftError

/-! A one-sided limit with an explicit error from a derivative bound. -/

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

lemma primitive_limit (ha : 0 ≤ α) (hB : 0 ≤ B)
    (hd : ∀ᶠ y in 𝓝[>] (0:ℝ), HasDerivAt f (g y) y ∧ ‖g y‖ ≤ B*y^α) :
    ∃ c : ℂ, Tendsto f (𝓝[>] 0) (𝓝 c) ∧
      ∀ᶠ y in 𝓝[>] (0:ℝ), ‖f y-c‖ ≤ B*y^(α+1) := by
  obtain ⟨u,hu,hU⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hd
  have est {y : ℝ} (hy : y ∈ Ioo (0:ℝ) u) {v t : ℝ} (hv : v ∈ Ioc (0:ℝ) y)
      (ht : t ∈ Ioc (0:ℝ) y) : ‖f v-f t‖ ≤ B*y^(α+1) := by
    have hh (s : ℝ) (hs : s ∈ Ioc (0:ℝ) y) :
        HasDerivAt f (g s) s ∧ ‖g s‖ ≤ B*s^α := hU ⟨hs.1,hs.2.trans_lt hy.2⟩
    have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (hh s hs).1.hasDerivWithinAt)
      (fun s hs => (hh s hs).2.trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.1.le hs.2 ha) hB))
      (convex_Ioc 0 y) ht hv
    rw [Real.rpow_add_one hy.1.ne',← mul_assoc]
    refine he.trans (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg hB (Real.rpow_nonneg hy.1.le _)))
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [ht.1,ht.2,hv.1,hv.2]
  have hc : Cauchy (map f (𝓝[>] 0)) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε hε => ?_⟩
    have he : Tendsto (fun y : ℝ => B*y^(α+1)) (𝓝[>] 0) (𝓝 0) := by
      have h := (Real.continuous_rpow_const (by linarith : 0 ≤ α+1)).continuousAt
        (x := 0) |>.continuousWithinAt (s := Ioi 0)
      simpa only [Real.zero_rpow (by linarith : α+1 ≠ 0),mul_zero] using
        (show Tendsto (fun y : ℝ => y^(α+1)) (𝓝[>] 0) (𝓝 ((0:ℝ)^(α+1))) from h).const_mul B
    have hi : ∀ᶠ y in 𝓝[>] (0:ℝ), y ∈ Ioo 0 u := Ioo_mem_nhdsGT hu
    obtain ⟨y,hy,hy'⟩ := (hi.and
      (he.eventually (gt_mem_nhds hε))).exists
    refine ⟨f '' Ioc 0 y,image_mem_map (Ioc_mem_nhdsGT hy.1),?_⟩
    rintro _ ⟨v,hv,rfl⟩ _ ⟨t,ht,rfl⟩
    rw [dist_eq_norm]
    exact (est hy hv ht).trans_lt hy'
  obtain ⟨c,hc'⟩ := CompleteSpace.complete hc
  have hl : Tendsto f (𝓝[>] 0) (𝓝 c) := hc'
  refine ⟨c,hl,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hu] with y hy
  apply le_of_tendsto (tendsto_const_nhds.sub hl).norm
  filter_upwards [Ioc_mem_nhdsGT hy.1] with t ht
  exact est hy ⟨hy.1,le_rfl⟩ ht

end Drift
end DelayedHopf
