module

public import HopfSolutions.Proof.FeedBound

/-! A fixed buffer for all translated product data in the half-plane before the earliest arrival. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace DiskFlow


open Carrier Clock

variable {a : Data} {η h l u B D k K s : ℝ} {z t : ℂ}

lemma norm_time (ha : a.Valid) (t : ℂ) : ‖productTime a t‖ = r a t.re := by
  rw [productTime,norm_div,norm_neg,Complex.norm_exp,norm_mul,Complex.norm_ofNat,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha.M_pos,r]
  simp [Complex.mul_re,Complex.mul_im]

lemma time_margin (ha : a.Valid) (hs : 0 < s) (ht : t.re ≤ value a s - h) :
    ‖productTime a t‖*s ≤ Real.exp (-(2*a.M*h)) := by
  have hm := mul_pos zero_lt_two ha.M_pos
  rw [norm_time ha,r,div_mul_eq_mul_div,div_le_iff₀ hm,← le_div_iff₀ hs,
    mul_div_assoc,← Real.exp_log (div_pos hm hs),← Real.exp_add,Real.exp_le_exp]
  have ht' := (le_div_iff₀ hm).mp (le_sub_iff_add_le.mp ht)
  linarith

lemma buffer (ha : a.Valid) (hh : 0 < h) (hl : 0 < l) (hu : 0 < u) :
    ∃ B D : ℝ, 0 < B ∧ 0 < D ∧ ∀ s ∈ Icc l u, ∀ t : ℂ, t.re ≤ value a s - h →
      ‖productTime a t‖ ≤ B ∧ (‖productTime a t‖+D)*(s+D) < 1 := by
  let e := Real.exp (-(2*a.M*h))
  have he : e < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by have := ha.M_pos; positivity))
  let B := 1/l
  have hb : 0 < B := by unfold B; positivity
  let D := min 1 ((1-e)/2/(1+B+u))
  have hh' := sub_pos.mpr he
  have hd : 0 < D := by unfold D; positivity
  have hD : D*(1+B+u) ≤ (1-e)/2 := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  refine ⟨B,D,hb,hd,fun s hs t ht => ?_⟩
  have hm := time_margin ha (hl.trans_le hs.1) ht
  have hm' : ‖productTime a t‖*s ≤ e := hm
  have hv : ‖productTime a t‖ ≤ B := (le_div_iff₀ hl).mpr
    ((mul_le_mul_of_nonneg_left hs.1 (norm_nonneg _)).trans (hm.trans he.le))
  have ht' := mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (show D ≤ 1 from min_le_left ..) hv) hs.2) hd.le
  exact ⟨hv,by linarith only [ht',hD,hm',he]⟩

structure Buffer (a : Data) (η h k K B D : ℝ) : Prop where
  radius : 0 < k
  size : 0 < K
  time : 0 < B
  margin : 0 < D
  feed_cap : ∀ X z, ‖z‖ ≤ k → Cap K (feed a η X z)
  safe : ∀ X z, ‖z‖ ≤ k → ∀ t : ℂ, t.re ≤ tStar a η-h →
    Safe B D (datum a η X z) (productTime a t)

theorem buffer_exists (ha : a.Valid) (hh : 0 < h) :
    ∃ k K B D : ℝ, 0 < k ∧ 0 < K ∧ 0 < B ∧ 0 < D ∧
      ∀ᶠ η in 𝓝[>] (0:ℝ), Buffer a η h k K B D := by
  obtain ⟨l,u,hl,hu,hm⟩ := S_large ha
  obtain ⟨B,D,hB,hD,h⟩ := buffer ha hh hl hu
  obtain ⟨k,K,hk,hK,hp⟩ := perturbation ha hD
  refine ⟨k,K,B,D,hk,hK,hB,hD,?_⟩
  filter_upwards [hm,hp] with η hs hp'
  obtain ⟨Y,hy,hs'⟩ := hs
  have he := (isLeast_of_max ha hy (hl.trans_le hs'.1)).csInf_eq
  refine ⟨hk,hK,hB,hD,fun X z hz => (hp' X z hz).1,fun X z hz t ht => ?_⟩
  rw [show tStar a η = value a (S a η Y) from he] at ht
  obtain ⟨ht',ht''⟩ := h _ hs' t ht
  exact ⟨ht',(mul_le_mul_of_nonneg_left ((hp' X z hz).2.trans
    (add_le_add (hy (mem_univ X)) le_rfl)) (by positivity :
      0 ≤ ‖productTime a t‖+D)).trans_lt ht''⟩

end DiskFlow
end DelayedHopf
