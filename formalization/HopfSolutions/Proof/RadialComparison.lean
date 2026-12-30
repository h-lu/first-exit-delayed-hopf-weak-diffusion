module

public import HopfSolutions.Proof.RadialWeight

/-! Scalar comparison by a bounded integrating factor for lower supports. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Radial

open Passage Tracks Scaled Modal
open DelayedHopf.Growth hiding amp

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ R₀ x y w s u L M D : ℝ}
variable {t z c : ℂ} {Z : ℝ → ℂ} {f g h : ℝ → ℝ} {F : Frame} {I : Set ℝ}

lemma decreasing (hxy : x ≤ y) (hc : ContinuousOn f (Icc x y))
    (hs : ∀ s ∈ Icc x y, Support f (Icc x y) s 0) :
    f y ≤ f x := by
  apply compare_le hc (continuousOn_const (c := f x)) le_rfl hxy 0
  intro s h _
  exact ⟨_,_,hs s (Ioc_subset_Icc_self h),hasDerivWithinAt_const ..,by simp⟩

lemma integrate (hxy : x ≤ y) (hc : ContinuousOn f (Icc x y))
    (hs : ∀ s ∈ Icc x y, ∃ d, HasDerivWithinAt g d (Icc x y) s ∧
      Support f (Icc x y) s (d * f s)) :
    f y ≤ f x * Real.exp (g y-g x) := by
  have hg : ContinuousOn g (Icc x y) := fun s ht => by
    obtain ⟨_,hd,_⟩ := hs s ht
    exact hd.continuousWithinAt
  have he := hc.mul hg.neg.rexp
  have hh : f y*Real.exp (-g y) ≤ f x*Real.exp (-g x) := by
    apply decreasing hxy he
    intro s ht
    obtain ⟨d,hd,hf⟩ := hs s ht
    apply (hf.mul hd.neg.exp (fun _ _ => (Real.exp_pos _).le) ht).le
    simp only [Pi.neg_apply]
    exact le_of_eq (by ring)
  rw [Real.exp_neg,Real.exp_neg,← div_eq_mul_inv,← div_eq_mul_inv] at hh
  rw [Real.exp_sub,← mul_div_assoc,le_div_iff₀ (Real.exp_pos _)]
  exact (div_le_div_iff₀ (Real.exp_pos _) (Real.exp_pos _)).mp hh

lemma fixed (hxy : x ≤ y) (hc : ContinuousOn f (Icc x y))
    (hs : ∀ s ∈ Icc x y, Support f (Icc x y) s (K * f s)) :
    f y ≤ f x * Real.exp (K*(y-x)) := by
  rw [mul_sub]
  exact integrate (g := fun s => K*s) hxy hc fun s ht =>
    ⟨K,by simpa using ((hasDerivAt_id' s).const_mul K).hasDerivWithinAt (s := Icc x y),hs s ht⟩

lemma radial_step (hs : s ∈ I) (hd : HasDerivAt Z (-1) s)
    (hr : Range η ‖Z s‖) (hk : 0 < K) (h : Room a b η)
    (hn : 0 ≤ (a.Λ*Z s).re ∨ 0 ≤ (a.Λ*conj (Z s)).re)
    (hw : weight η w ‖Z s‖ ≤ factor a b * sumWeight η ‖Z s‖)
    (hp : 0 ≤ f s)
    (hf : Support f I s (rayRate (Z s) * f s + rateCost K *
      (weight η w ‖Z s‖/‖Z s‖) * (f s + η/‖Z s‖))) :
    ∃ d, HasDerivWithinAt (fun y => allowance a b K * potential η 1 (Z y)) d I s ∧
      Support (fun y => f y * ‖Z y‖ + η) I s (d * (f s * ‖Z s‖ + η)) := by
  obtain ⟨A,ha,hh⟩ := potential_D hd (by simp) hr
  have hv := upper_rate h hk hr hn hw hh
  refine ⟨_,(ha.const_mul (allowance a b K)).hasDerivWithinAt,?_⟩
  have ht := hf.mul (norm_D hd hr.rp).hasDerivWithinAt (fun _ _ => norm_nonneg _) hs
  apply (ht.add (Support.of_deriv (hasDerivWithinAt_const s I η))).le
  have hu : 0 ≤ rayRate (Z s) - speed 1 (Z s)/‖Z s‖ := by
    rw [rayRate,speed_div]
    exact sub_nonneg.mpr (le_max_left ..)
  have he := hr.ep
  have hz := hr.rp
  have hg := mul_le_mul_of_nonneg_right hv (show 0 ≤ f s * ‖Z s‖ + η by positivity)
  apply le_trans _ hg
  have hb := mul_nonneg hu he.le
  simp only [div_eq_mul_inv] at hb ⊢
  field_simp at hb ⊢
  linarith only [hb]


def innerCost (a : Data) (b : Setup) (K M : ℝ) :=
  (M+1)*Real.exp (36*allowance a b K)

lemma integrate_inner (h : Room a b η) (hk : 0 < K) (hxy : x ≤ y) (hc : ContinuousOn f (Icc x y))
    (hx : f x * ‖Z x‖ ≤ M*η)
    (hd : ∀ s ∈ Icc x y, HasDerivAt Z (-1) s)
    (hr : ∀ s ∈ Icc x y, Range η ‖Z s‖)
    (hn : ∀ s ∈ Icc x y, 0 ≤ (a.Λ*Z s).re ∨ 0 ≤ (a.Λ*conj (Z s)).re)
    (hw : ∀ s ∈ Icc x y, weight η (F.rad b η s) ‖Z s‖ ≤ factor a b * sumWeight η ‖Z s‖)
    (hp : ∀ s ∈ Icc x y, 0 ≤ f s)
    (hf : ∀ s ∈ Icc x y, Support f (Icc x y) s (rayRate (Z s)*f s + rateCost K *
      (weight η (F.rad b η s) ‖Z s‖/‖Z s‖) * (f s + η/‖Z s‖))) :
    f y ≤ innerCost a b K M * η/‖Z y‖ := by
  have hu : ContinuousOn Z (Icc x y) :=
    fun s hs => (hd s hs).continuousAt.continuousWithinAt
  have ht := integrate hxy ((hc.mul hu.norm).add continuousOn_const)
    (fun s hs => radial_step hs (hd s hs) (hr s hs) hk h (hn s hs)
      (hw s hs) (hp s hs) (hf s hs))
  have he := h.ep
  have h₁ := left_mem_Icc.mpr hxy
  have h₂ := right_mem_Icc.mpr hxy
  have ha := allowance_pos h hk
  have hb : allowance a b K * potential η 1 (Z y) - allowance a b K * potential η 1 (Z x)
      ≤ 36*allowance a b K := by
    rw [← mul_sub,mul_comm (36:ℝ)]
    exact mul_le_mul_of_nonneg_left (by
      linarith [(abs_le.mp (bounded (by simp : ‖(1:ℂ)‖ ≤ 2) (hr x h₁))).1,
        (abs_le.mp (bounded (by simp : ‖(1:ℂ)‖ ≤ 2) (hr y h₂))).2]) ha.le
  rw [le_div_iff₀ (hr y h₂).rp]
  apply (le_add_of_nonneg_right he.le).trans
  apply ht.trans
  apply (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb)
    (add_nonneg (mul_nonneg (hp x h₁) (norm_nonneg _)) he.le)).trans
  apply (mul_le_mul_of_nonneg_right (add_le_add hx le_rfl) (Real.exp_pos _).le).trans_eq
  unfold innerCost
  ring
end Radial
end DelayedHopf
