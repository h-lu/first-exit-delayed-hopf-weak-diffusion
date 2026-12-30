module

public import HopfSolutions.Proof.SpectralExponent

/-! Lower supporting functions give upper bounds at left-sided maxima, even when a coefficient vanishes. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Growth

open Tracks Passage Spectral

variable {x y t s r a' b' c A B C D L M : ℝ} {I : Set ℝ} {f g h ρ : ℝ → ℝ}
variable {u : ℝ → ℂ} {z v w : ℂ} {m k d : ℕ} {i : Channel} {n : ℤ}

def Support (f : ℝ → ℝ) (I : Set ℝ) (x b : ℝ) : Prop :=
  ∃ g d, HasDerivWithinAt g d I x ∧ g x = f x ∧ (∀ y ∈ I, g y ≤ f y) ∧ d ≤ b

lemma Support.le (hf : Support f I x A) (hh : A ≤ B) : Support f I x B := by
  obtain ⟨g,d,h₁,h₂,h₃,h₄⟩ := hf
  exact ⟨g,d,h₁,h₂,h₃,h₄.trans hh⟩

lemma Support.of_deriv (hf : HasDerivWithinAt f A I x) : Support f I x A :=
  ⟨_,_,hf,rfl,fun _ _ => le_rfl,le_rfl⟩

lemma Support.add (hf : Support f I x A) (hg : Support g I x B) :
    Support (fun y => f y + g y) I x (A+B) := by
  obtain ⟨p,d,h₁,h₂,h₃,h₄⟩ := hf
  obtain ⟨q,e,k₁,k₂,k₃,k₄⟩ := hg
  exact ⟨_,_,h₁.add k₁,congrArg₂ (· + ·) h₂ k₂,fun y hy => add_le_add (h₃ y hy) (k₃ y hy),
    add_le_add h₄ k₄⟩

lemma Support.minus (hf : Support f I x A) (hg : HasDerivWithinAt g B I x) :
    Support (fun y => f y - g y) I x (A-B) := by
  simpa only [sub_eq_add_neg,Pi.neg_apply] using hf.add (of_deriv hg.neg)

lemma Support.mul (hf : Support f I x A) (hg : HasDerivWithinAt g B I x)
    (hp : ∀ y ∈ I, 0 ≤ g y) (hx : x ∈ I) :
    Support (fun y => f y*g y) I x (A*g x+f x*B) := by
  obtain ⟨p,d,h₁,h₂,h₃,h₄⟩ := hf
  exact ⟨_,_,h₁.mul hg,congrArg (· * g x) h₂,
    fun y hy => mul_le_mul_of_nonneg_right (h₃ y hy) (hp y hy),
    add_le_add (mul_le_mul_of_nonneg_right h₄ (hp x hx)) (by rw [h₂])⟩

lemma Support.const_mul (hf : Support f I x A) (hc : 0 ≤ c) :
    Support (fun y => c*f y) I x (c*A) := by
  obtain ⟨p,d,h₁,h₂,h₃,h₄⟩ := hf
  exact ⟨_,_,h₁.const_mul c,congrArg (c * ·) h₂,
    fun y hy => mul_le_mul_of_nonneg_left (h₃ y hy) hc,
    mul_le_mul_of_nonneg_left h₄ hc⟩

lemma Support.sum {ι : Type*} {S : Finset ι} {u : ι → ℝ → ℝ} {v : ι → ℝ}
    (h : ∀ j ∈ S, Support (u j) I x (v j)) :
    Support (fun y => ∑ j ∈ S, u j y) I x (∑ j ∈ S, v j) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact of_deriv (hasDerivWithinAt_const ..)
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma Support.max_nonneg (hf : Support f (Icc x y) t A) (ht : t ∈ Ioc x y)
    (hm : IsMaxOn f (Icc x y) t) : 0 ≤ A := by
  obtain ⟨p,d,h₁,h₂,h₃,h₄⟩ := hf
  have hs : Icc x y ∈ 𝓝[<] t := mem_of_superset (Ico_mem_nhdsLT ht.1)
    fun _ hh => ⟨hh.1,hh.2.le.trans ht.2⟩
  have hd := h₁.mono_of_mem_nhdsWithin hs
  have hh := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp hd
  apply le_trans _ h₄
  apply ge_of_tendsto hh
  filter_upwards [hs,self_mem_nhdsWithin] with v hv hv'
  rw [slope_def_field,h₂]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr ((h₃ v hv).trans (hm hv)))
    (sub_nonpos.mpr (show v < t from hv').le)


lemma projection (z : ℂ) : ∃ q : ℂ, ‖q‖ ≤ 1 ∧ q*z = (‖z‖:ℂ) := by
  by_cases hz : z = 0
  · exact ⟨0,by simp,by simp [hz]⟩
  exact ⟨(‖z‖:ℂ)/z,by simp [hz],
    div_mul_cancel₀ _ hz⟩

lemma modulus (h : HasDerivWithinAt u (z*u x+w) I x) :
    Support (fun y => ‖u y‖) I x (z.re * ‖u x‖ + ‖w‖) := by
  obtain ⟨q,hq,he⟩ := projection (u x)
  have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt x (h.const_mul q)
  refine ⟨fun t => (q*u t).re,_,hd,by simp [he],fun y _ => ?_,?_⟩
  · exact (Complex.re_le_norm _).trans
      ((norm_mul ..).le.trans (mul_le_of_le_one_left (norm_nonneg _) hq))
  change (q*(z*u x+w)).re ≤ _
  rw [mul_add,mul_left_comm,he,Complex.add_re,Complex.mul_re,Complex.ofReal_im,
    Complex.ofReal_re,mul_zero,sub_zero]
  exact add_le_add le_rfl ((Complex.re_le_norm _).trans
    ((norm_mul ..).le.trans (mul_le_of_le_one_left (norm_nonneg _) hq)))

lemma barrier (hf : ContinuousOn f (Icc x y)) (hx : f x ≤ 0) (hc : x ≤ y)
    (h : ∀ t ∈ Ioc x y, 0 < f t → ∃ A < (0:ℝ), Support f (Icc x y) t A) :
    f y ≤ 0 := by
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hc) hf
  apply le_trans (hm (right_mem_Icc.mpr hc))
  by_contra! hp
  have he : x < t := lt_of_le_of_ne ht.1 (by rintro rfl; exact hp.not_ge hx)
  obtain ⟨A,hA,ha⟩ := h t ⟨he,ht.2⟩ hp
  exact hA.not_ge (ha.max_nonneg ⟨he,ht.2⟩ hm)

lemma compare (hf : ContinuousOn f (Icc x y)) (hg : ContinuousOn g (Icc x y))
    (hx : f x ≤ g x) (hc : x ≤ y) (c : ℝ)
    (h : ∀ t ∈ Ioc x y, g t < f t → ∃ A B,
      Support f (Icc x y) t A ∧ HasDerivWithinAt g B (Icc x y) t ∧ A-B < c*(f t-g t)) :
    f y ≤ g y := by
  let w := fun t => Real.exp (-c*t)
  suffices (f y-g y)*w y ≤ 0 from sub_nonpos.mp
    (nonpos_of_mul_nonpos_left this (Real.exp_pos _))
  apply barrier (f := fun t => (f t-g t)*w t) ((hf.sub hg).mul (by unfold w; fun_prop))
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (Real.exp_pos _).le) hc
  intro t ht hp
  obtain ⟨A,B,h₁,h₂,h₃⟩ := h t ht (sub_pos.mp (pos_of_mul_pos_left hp (Real.exp_pos _).le))
  have hd : HasDerivAt w (w t * -c) t := by
    simpa [w] using ((hasDerivAt_id' t).const_mul (-c)).exp
  refine ⟨_,?_,(h₁.minus h₂).mul hd.hasDerivWithinAt (fun _ _ => (Real.exp_pos _).le)
    ⟨ht.1.le,ht.2⟩⟩
  linarith only [mul_lt_mul_of_pos_right h₃ (show 0 < w t from Real.exp_pos _)]


lemma compare_le (hf : ContinuousOn f (Icc x y)) (hg : ContinuousOn g (Icc x y))
    (hx : f x ≤ g x) (hc : x ≤ y) (c : ℝ)
    (h : ∀ t ∈ Ioc x y, g t < f t → ∃ A B,
      Support f (Icc x y) t A ∧ HasDerivWithinAt g B (Icc x y) t ∧ A-B ≤ c*(f t-g t)) :
    f y ≤ g y := by
  apply compare hf hg hx hc (c+1)
  intro t ht hp
  obtain ⟨A,B,h₁,h₂,h₃⟩ := h t ht hp
  exact ⟨_,_,h₁,h₂,by linarith⟩

end Growth
end DelayedHopf
