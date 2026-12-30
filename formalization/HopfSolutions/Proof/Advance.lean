module
public import HopfStatements.Exits
public import HopfSolutions.Proof.LinearLaw
public import HopfSolutions.Proof.Rescale

/-! The strict advance, including its coefficient, from the same nonlinear estimates that locate the two first hits. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf


variable {a : Data} {χ₀ h₁ ρ₀ ρ : ℝ} {j : Observer}

lemma eps_log_le_cube {η : ℝ} (he : 0 < η) (hl : η * L η ≤ 1) :
    eps η * L η ≤ η^3 := by
  rw [eps,show η ^ 4 * L η = η^3 * (η*L η) by ring]
  exact mul_le_of_le_one_right (pow_pos he _).le hl

lemma ClockExists.close (ha : a.Valid) (hc : ClockExists a) :
    ∃ K > (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), |sa a η - s₀ a η| ≤ K * η^3 := by
  obtain ⟨K,hK,h⟩ := hc
  have hp := div_pos ha.Y_pos ha.p_pos
  refine ⟨K+a.Y/a.p,add_pos hK hp,?_⟩
  filter_upwards [h,eta_small] with η hh he
  rw [sa, slow, add_sub_cancel_left,abs_mul,abs_of_pos (pow_pos he.1 _),mul_comm (K + _)]
  exact mul_le_mul_of_nonneg_left
    ((abs_add_le _ _).trans (add_le_add hh.2.2.1 (abs_of_pos hp).le)) (pow_pos he.1 _).le

/-- The weaker O(η³) localization around s₀ used only for comparing experiments. -/
def LocalHit (a : Data) (χ₀ : ℝ) (j : Observer) (ρ : ℝ) : Prop :=
  ∃ K > (0 : ℝ), Uniform a χ₀ fun η _ u =>
    ∃ s, First a j u ρ s ∧ |s - s₀ a η| ≤ K * η^3

lemma PeakLaw.localHit (ha : a.Valid) (hc : ClockExists a) (h : PeakLaw a χ₀ ρ) :
    LocalHit a χ₀ .peak ρ := by
  obtain ⟨K,hK,hk⟩ := h
  obtain ⟨B,hB,hb⟩ := hc.close ha
  refine ⟨K+B,add_pos hK hB,?_⟩
  unfold Uniform
  filter_upwards [hb,hk 1 zero_lt_one,eta_small] with η h₁ h₂ he χ hχ u hu
  obtain ⟨s,hs,ht,_⟩ := h₂ χ hχ u hu
  refine ⟨s,hs,(abs_sub_le _ (sa a η) _).trans ?_⟩
  rw [add_mul]
  rw [mul_assoc] at ht
  exact add_le_add (ht.trans (mul_le_mul_of_nonneg_left (eps_log_le_cube he.1 he.2.2.2) hK.le)) h₁

lemma BulkLaw.localHit (ha : a.Valid) (hc : ClockExists a) (h : BulkLaw a χ₀ h₁ ρ) :
    LocalHit a χ₀ .rms ρ := by
  obtain ⟨⟨⟨l,v,hl,_,hq⟩,_⟩,_,K,_,hK,hk⟩ := h
  obtain ⟨B,hB,hb⟩ := hc.close ha
  refine ⟨K+|v|+B,by positivity,?_⟩
  unfold Uniform
  filter_upwards [hb,hk 1 zero_lt_one,eta_small,hq] with η ha' h₂ he hd χ hχ u hu
  obtain ⟨_,r,_,hs,ht,_⟩ := h₂ χ hχ u hu
  have hv : |delay a ρ η| ≤ |v| := by
    rw [abs_of_pos (hl.trans_le hd.1.1)]
    exact hd.1.2.trans (le_abs_self _)
  have h₀ : |sa a η + η^3 * delay a ρ η - sa a η| ≤ |v| * η^3 := by
    rw [add_sub_cancel_left,abs_mul,abs_of_pos (pow_pos he.1 _),mul_comm |v|]
    exact mul_le_mul_of_nonneg_left hv (pow_pos he.1 _).le
  refine ⟨r,hs,(abs_sub_le _ (sa a η) _).trans ?_⟩
  rw [add_mul,add_mul]
  rw [mul_assoc] at ht
  exact add_le_add ((abs_sub_le _ (sa a η + η^3*delay a ρ η) _).trans
    (add_le_add (ht.trans (mul_le_mul_of_nonneg_left
      (eps_log_le_cube he.1 he.2.2.2) hK.le)) h₀)) ha'

lemma LocalHit.advance (ha : a.Valid) (hρ : 0 < ρ) (h : LocalHit a χ₀ j ρ) :
    Advance a χ₀ j ρ := by
  obtain ⟨B,hB,hb⟩ := h
  obtain ⟨R,_,hl⟩ := Band.linearLaw ha j hρ
  obtain ⟨_,K,_,hK,hk⟩ := hl R le_rfl
  refine ⟨K+B,add_pos hK hB,?_⟩
  unfold Uniform
  filter_upwards [hb,hk,eta_small,(linCenter_large ha).eventually (eventually_gt_atTop (K+B))]
    with η h₁ h₂ he hg χ hχ u hu
  obtain ⟨s,hs,hs'⟩ := h₁ χ hχ u hu
  obtain ⟨_,_,hwp,_,_,_,_,hlin⟩ := h₂
  refine ⟨hwp,fun v hv => ?_⟩
  obtain ⟨r,hr,_,hr'⟩ := hlin v hv
  have h0 : |(r-s) - η^3 * L η / (2*a.M)| ≤ (K+B)*η^3 := by
    rw [show (r-s) - η^3 * L η / (2*a.M) =
      (r - slow a η (linCenter a η)) - (s - s₀ a η) by unfold slow linCenter; ring,add_mul]
    exact (abs_sub _ _).trans (add_le_add hr' hs')
  have h3 := pow_pos he.1 3
  have h4 := mul_lt_mul_of_pos_right hg h3
  rw [linCenter] at h4
  refine ⟨s,r,hs,hr,?_,h0⟩
  rw [div_mul_eq_mul_div,mul_comm (L η)] at h4
  linarith [(abs_le.mp h0).1]

lemma LeadingLaws.peakAdvance (ha : a.Valid) (h : LeadingLaws a χ₀ h₁ ρ₀)
    (hρ : ρ ∈ Ioc 0 (Real.sqrt a.p)) : Advance a χ₀ .peak ρ :=
  ((h.2.2.2.1 ρ hρ).localHit ha h.2.1).advance ha hρ.1

lemma LeadingLaws.bulkAdvance (ha : a.Valid) (h : LeadingLaws a χ₀ h₁ ρ₀)
    (hρ : ρ ∈ Ioc 0 ρ₀) : Advance a χ₀ .rms ρ :=
  ((h.2.2.2.2.2.2 ρ hρ).localHit ha h.2.1).advance ha hρ.1

end DelayedHopf
