module

public import HopfSolutions.Proof.Crossing

/-! The linear first-exit law for all positive fixed thresholds and both observers. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Band
variable {a : Data} {C : ℝ}


lemma bracket_width (ha : a.Valid) {ρ K : ℝ} (hρ : 0 < ρ) (hK : 0 < K) :
    ∃ J > (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), J * η^2 ≤ 1 ∧
    a.M / 2 * (J * η^2) ≤ 1 ∧ K * η^2 < ρ * (a.M / 2 * (J * η^2)) / 2 := by
  let J := 4*(K+1)/(ρ*a.M)
  have hm := ha.M_pos
  have hJ : 0 < J := by unfold J; positivity
  have h : Tendsto (fun η : ℝ => J * η^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (eta_tendsto.pow 2).const_mul J
  refine ⟨J,hJ,?_⟩
  filter_upwards [eta_small,h.eventually (ge_mem_nhds zero_lt_one),
    (h.const_mul (a.M/2)).eventually (ge_mem_nhds (by linarith : a.M/2*0 < 1))]
    with η he h₁ h₂
  refine ⟨h₁,h₂,?_⟩
  have h₃ : ρ * (a.M / 2 * (J * η^2)) / 2 = (K+1) * η^2 := by
    unfold J
    field_simp
    norm_num
  rw [h₃]
  exact mul_lt_mul_of_pos_right (by linarith) (pow_pos he.1 _)

theorem linearLaw {ρ : ℝ} (ha : a.Valid) (j : Observer) (hρ : 0 < ρ) :
    LinearLaw a j ρ := by
  obtain ⟨R₀,hR₀,h⟩ := control ha j ρ
  refine ⟨R₀,hR₀,?_⟩
  intro R hR
  obtain ⟨b,U,D,hb,hU,hD,hc⟩ := h R hR
  obtain ⟨V,hV,hv⟩ := comparison ha (R+1)
  obtain ⟨J,hJ,hj⟩ := bracket_width ha hρ hV
  let K := max (max U (D/a.M)) (max J (R+1))
  have hu : U ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hd : D/a.M ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hj' : J ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hr : R+1 ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨b,K,hb,hU.trans_le hu,?_⟩
  filter_upwards [hc,hv,hj,early_field ha hρ,slow_window ha (R+1),eta_small]
    with η hη hf he hi hw hs
  obtain ⟨hl,hk,ht⟩ := hη
  obtain ⟨t,ht',hun,hg⟩ := ht.root ha hρ
  have hp := ht.pos
  have hL : 0 ≤ L η := by linarith [hs.2.2.1]
  refine ⟨hl,hk.trans hu,linear_wellPosed ha hp,t,ht',hun,?_,?_⟩
  · apply (ht.location ha hρ (ht.mem ht'.1) hg).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd hp.le) hL
  · intro u hu
    obtain ⟨s,hs,h₁,h₂⟩ := ht.hit ha hρ ht'.1 hg (by positivity : 0 ≤ J * η^2) he.1 he.2.1
      hV.le he.2.2 hw hu (hi u hu) (hf u hu j)
    refine ⟨s,hs,?_,h₂.trans (mul_le_mul_of_nonneg_right hr (by positivity))⟩
    rw [show η ^ 3 * (J * η ^ 2) = J * η ^ 5 by ring] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right hj' (by positivity))

end Band
end DelayedHopf
