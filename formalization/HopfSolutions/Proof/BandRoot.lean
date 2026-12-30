module

public import HopfSolutions.Proof.LogSlope

/-! Existence, uniqueness and expansion on every sufficiently large fixed window. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Band
variable {a : Data} {C : ℝ}


def times (a : Data) (η R : ℝ) := Icc 0 (linCenter a η + (R+1))

structure Control (a : Data) (j : Observer) (ρ η R D : ℝ) : Prop where
  pos : 0 < η
  radius : 0 < R
  large : R + 1 ≤ linCenter a η
  lower : ∀ t ∈ times a η R, 0 < B a j η t
  bound : ∀ t ∈ times a η R, |logRatio a j ρ η t| ≤ a.M * R
  lip : ∀ t ∈ times a η R, ∀ u ∈ times a η R,
    |logRatio a j ρ η t - logRatio a j ρ η u| ≤ a.M / 2 * |t-u|
  err : ∀ t ∈ times a η R, |logRatio a j ρ η t - logRatio a j ρ η 0| ≤ D * η * L η

variable {j : Observer} {ρ η R D t u : ℝ}

lemma control (ha : a.Valid) (j : Observer) (ρ : ℝ) :
    ∃ R₀ > (0 : ℝ), ∀ R ≥ R₀, ∃ b K D : ℝ, 0 < b ∧ 0 < K ∧ 0 < D ∧
      ∀ᶠ η in 𝓝[>] (0 : ℝ), b ≤ envelope j (Cwave a η) ∧ envelope j (Cwave a η) ≤ K ∧
      Control a j ρ η R D := by
  obtain ⟨b,K,W,hb,hK,hW,h⟩ := log_origin ha ρ
  have hm := ha.M_pos
  have hr : 0 < (W+1)/a.M := by positivity
  refine ⟨_,hr,?_⟩
  intro R hR
  obtain ⟨D,hD,hd⟩ := log_control ha (R+1) ρ
  refine ⟨b,K,D,hb,hK,hD,?_⟩
  filter_upwards [eta_small,h,hd,(linCenter_large ha).eventually (eventually_ge_atTop (R+1))]
    with η he h₀ h₁ hc
  obtain ⟨hu,hv,hw⟩ := h₀ j
  rw [← B_zero]
  refine ⟨hu,hv,he.1,hr.trans_le hR,hc,fun t ht => (h₁ j t ht).1,?_,
    fun t ht => (h₁ j t ht).2.1,fun t ht => (h₁ j t ht).2.2.1⟩
  intro t ht
  rw [← sub_add_cancel (logRatio a j ρ η t) (logRatio a j ρ η 0)]
  apply (abs_add_le _ _).trans
  linarith [(h₁ j t ht).2.2.2,(div_le_iff₀ hm).mp hR]

lemma Control.mem (h : Control a j ρ η R D) (ht : |t-linCenter a η| ≤ R) :
    t ∈ times a η R := by
  rw [abs_le] at ht
  exact ⟨by linarith [h.large], by linarith⟩

lemma Control.zero (h : Control a j ρ η R D) : 0 ∈ times a η R :=
  ⟨le_rfl, by linarith [h.large,h.radius]⟩

lemma Control.mono (ha : a.Valid) (h : Control a j ρ η R D) :
    StrictMonoOn (gauge a j ρ η) (times a η R) := by
  intro t ht u hu htu
  have hlt := mul_pos (half_pos ha.M_pos) (sub_pos.mpr htu)
  exact sub_pos.mp (hlt.trans_le (gauge_slope htu.le (h.lip u hu t ht)))

lemma Control.root (ha : a.Valid) (hρ : 0 < ρ) (h : Control a j ρ η R D) :
    ∃ t, BandRoot a η j ρ R t ∧ (∀ z, BandRoot a η j ρ R z → z = t) ∧
      gauge a j ρ η t = 0 := by
  let l := linCenter a η - R
  let r := linCenter a η + R
  have hl : l ∈ times a η R := h.mem (by simp [l,abs_of_pos h.radius])
  have hr : r ∈ times a η R := h.mem (by simp [r,abs_of_pos h.radius])
  have h₁ : gauge a j ρ η l ≤ 0 := by
    have := (abs_le.mp (h.bound l hl)).2
    unfold gauge
    unfold l at *
    linarith
  have h₂ : 0 ≤ gauge a j ρ η r := by
    have := (abs_le.mp (h.bound r hr)).1
    unfold gauge
    unfold r at *
    linarith
  have hc := (gauge_continuous ha h.lip).mono (Icc_subset_Icc hl.1 hr.2)
  have hlr : l ≤ r := by unfold l r; linarith [h.radius]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hlr hc (show 0 ∈ Icc _ _ from ⟨h₁,h₂⟩)
  have hrt : |t-linCenter a η| ≤ R := by
    change linCenter a η - R ≤ t ∧ t ≤ linCenter a η + R at ht
    rw [abs_le]
    constructor <;> linarith
  have hm := h.mem hrt
  refine ⟨t,⟨hrt,(gauge_zero ha hρ h.pos (h.lower _ hm)).mpr he⟩,?_,he⟩
  intro z hz
  have hzm := h.mem hz.1
  exact (h.mono ha).injOn hzm hm
    (((gauge_zero ha hρ h.pos (h.lower _ hzm)).mp hz.2).trans he.symm)

lemma Control.location (ha : a.Valid) (hρ : 0 < ρ) (h : Control a j ρ η R D)
    (ht : t ∈ times a η R) (he : gauge a j ρ η t = 0) :
    |t - (linCenter a η + Real.log (ρ / envelope j (Cwave a η)) / a.M)| ≤ D/a.M * η * L η := by
  have hm := ha.M_pos
  have hz := h.lower 0 h.zero
  rw [← B_zero, Real.log_div hρ.ne' hz.ne']
  have heq : t - (linCenter a η + (Real.log ρ - Real.log (B a j η 0))/a.M) =
      (logRatio a j ρ η 0 - logRatio a j ρ η t)/a.M := by
    rw [eq_div_iff hm.ne',sub_mul,add_mul,div_mul_cancel₀ _ hm.ne']
    unfold gauge logRatio at *
    linarith
  rw [heq,abs_div,abs_of_pos hm,abs_sub_comm]
  apply (div_le_div_of_nonneg_right (h.err t ht) hm.le).trans
  exact le_of_eq (by ring)

end Band
end DelayedHopf
