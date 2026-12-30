module

public import HopfSolutions.Proof.EnergyTrace

/-! Scalar comparison with an exponential integrating factor and a first cutoff contact test. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace DampingEnergy

open Heat


lemma time_barrier {l r e c : ℝ} {f : ℝ → ℝ} (he : 0 < e)
    (hc : ContinuousOn f (Icc l r)) (hi : f l ≤ c) (hlr : l ≤ r)
    (hd : ∀ s ∈ Ioo l r, ∃ g, HasDerivAt f g s ∧ e*g ≤ 2*(c-f s)) :
    f r ≤ c := by
  let F := fun t => Real.exp ((2/e)*t)*(f t - c)
  have hf : ContinuousOn F (Icc l r) :=
    (show Continuous fun t => Real.exp ((2/e)*t) by fun_prop).continuousOn.mul
      (hc.sub continuousOn_const)
  have h' : ∀ s ∈ interior (Icc l r), DifferentiableAt ℝ F s ∧ deriv F s ≤ 0 := by
    rw [interior_Icc]
    intro s hs
    obtain ⟨g,hg,h⟩ := hd s hs
    have hh : HasDerivAt F (Real.exp ((2/e)*s) * ((2/e)*(f s-c)+g)) s := by
      convert (((hasDerivAt_id' s).const_mul (2/e)).exp).mul (hg.sub_const c) using 1
      ring
    refine ⟨hh.differentiableAt,hh.deriv.trans_le (mul_nonpos_of_nonneg_of_nonpos
      (Real.exp_pos _).le ?_)⟩
    apply nonpos_of_mul_nonpos_right _ he
    rw [mul_add,← mul_assoc, mul_div_cancel₀ _ he.ne']
    linarith
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc l r) hf
    (fun x hx => (h' x hx).1.differentiableWithinAt) (fun x hx => (h' x hx).2)
  have hv := (hanti ⟨le_rfl,hlr⟩ ⟨hlr,le_rfl⟩ hlr).trans
    (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hi))
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hv (Real.exp_pos _))

lemma cutoff {l r K H : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc l r))
    (h0 : f l < K) (hh : H < K)
    (hb : ∀ s ∈ Ioo l r, f s < K → (∀ t ∈ Ioo l s, f t < K) → f s ≤ H) :
    ∀ s ∈ Icc l r, f s < K := by
  intro t ht
  by_contra! hn
  obtain ⟨s,hs⟩ := (hf.upperSemicontinuousOn.isCompact_inter_preimage_Ici
    isCompact_Icc K).exists_isLeast ⟨t,ht,hn⟩
  have hi : s ∈ Icc l r := hs.1.1
  have hK : K ≤ f s := hs.1.2
  have hlt : l < s := hi.1.lt_of_ne (by rintro rfl; exact h0.not_ge hK)
  have hp : ∀ x ∈ Ioo l s, f x < K := fun x hx => lt_of_not_ge fun h =>
    hx.2.not_ge (hs.2 ⟨⟨hx.1.le,hx.2.le.trans hi.2⟩,h⟩)
  have hn' : s ∈ closure (Ioo l s) := by rw [closure_Ioo hlt.ne]; exact ⟨hlt.le,le_rfl⟩
  have : NeBot (𝓝[Ioo l s] s) := mem_closure_iff_nhdsWithin_neBot.mp hn'
  apply hh.not_ge
  have ht' : ContinuousWithinAt f (Ioo l s) s :=
    (hf s hi).mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hi.2))
  refine hK.trans (le_of_tendsto ht' ?_)
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact hb x ⟨hx.1,hx.2.trans_le hi.2⟩ (hp x hx) (fun y hy => hp y ⟨hy.1,hy.2.trans hx.2⟩)

end DampingEnergy
end DelayedHopf
