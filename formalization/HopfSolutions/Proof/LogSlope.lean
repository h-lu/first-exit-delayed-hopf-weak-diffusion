module

public import HopfSolutions.Proof.Comparison
public import HopfSolutions.Proof.First

/-! Uniform logarithmic control. The global radius is chosen before a user-specified fixed window. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Band
variable {a : Data} {C : ℝ}


lemma log_dist {x y b : ℝ} (hb : 0 < b) (hx : b ≤ x) (hy : b ≤ y) :
    |Real.log x - Real.log y| ≤ |x-y| / b := by
  have aux (p q : ℝ) (hp : b ≤ p) (hq : b ≤ q) :
      Real.log p - Real.log q ≤ |p-q| / b := by
    have hp' := hb.trans_le hp
    have hq' := hb.trans_le hq
    rw [← Real.log_div hp'.ne' hq'.ne']
    apply (Real.log_le_sub_one_of_pos (div_pos hp' hq')).trans
    rw [div_sub_one hq'.ne']
    exact (div_le_div_of_nonneg_right (le_abs_self _) hq'.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hb hq)
  exact abs_sub_le_iff.mpr ⟨aux x y hx hy, by rw [abs_sub_comm]; exact aux y x hy hx⟩

def logRatio (a : Data) (j : Observer) (ρ η t : ℝ) := Real.log (B a j η t) - Real.log ρ

def gauge (a : Data) (j : Observer) (ρ η t : ℝ) :=
  a.M * (t - linCenter a η) + logRatio a j ρ η t

lemma log_origin (ha : a.Valid) (ρ : ℝ) :
    ∃ b K W : ℝ, 0 < b ∧ 0 < K ∧ 0 < W ∧ ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ j,
      b ≤ B a j η 0 ∧ B a j η 0 ≤ K ∧ |logRatio a j ρ η 0| ≤ W := by
  obtain ⟨b,hb,h⟩ := B_lower ha 1
  obtain ⟨K,hK,h'⟩ := B_upper ha 1
  refine ⟨b,K,|Real.log b| + |Real.log K| + |Real.log ρ| + 1,hb,hK,by positivity,?_⟩
  filter_upwards [h,h',slow_interval ha 1] with η he hf h₀ j
  have hx := he j 0 h₀
  have hy := hf j 0 h₀
  refine ⟨hx,hy,abs_le.mpr ?_⟩
  unfold logRatio
  constructor <;> linarith [Real.log_le_log hb hx,Real.log_le_log (hb.trans_le hx) hy,
    abs_nonneg (Real.log b),abs_nonneg (Real.log K),neg_le_abs (Real.log b),
    le_abs_self (Real.log K),neg_le_abs (Real.log ρ),le_abs_self (Real.log ρ)]

lemma log_control (ha : a.Valid) (C ρ : ℝ) :
    ∃ D > (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∀ j, ∀ t ∈ Icc 0 (linCenter a η + C), 0 < B a j η t ∧
      (∀ u ∈ Icc 0 (linCenter a η + C),
        |logRatio a j ρ η t - logRatio a j ρ η u| ≤ a.M/2 * |t-u|) ∧
      |logRatio a j ρ η t - logRatio a j ρ η 0| ≤ D * η * L η ∧
      |logRatio a j ρ η t - logRatio a j ρ η 0| ≤ 1 := by
  obtain ⟨b,hb,h⟩ := B_lower ha C
  obtain ⟨K,hK,h'⟩ := B_lip ha C
  let Z := 1 / (2*a.M) + |C|
  let D := K / b * Z
  have hm := ha.M_pos
  have hZ : 0 < Z := by unfold Z; positivity
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D,hD,?_⟩
  filter_upwards [h,h',eta_small,slow_interval ha C,
    (eta_tendsto.const_mul (K/b)).eventually (ge_mem_nhds (by linarith : K/b*0 < a.M/2)),
    (tendsto_eta_L.const_mul D).eventually (ge_mem_nhds (by linarith : D*0 < 1))]
    with η he hf hη h₀ hs hd j t ht
  have hl (u : ℝ) (hu : u ∈ Icc 0 (linCenter a η + C)) :
      |logRatio a j ρ η t - logRatio a j ρ η u| ≤ (K/b) * η * |t-u| := by
    rw [logRatio,logRatio,sub_sub_sub_cancel_right]
    apply (log_dist hb (he j t ht) (he j u hu)).trans
    apply (div_le_div_of_nonneg_right (hf j t ht u hu) hb.le).trans
    exact le_of_eq (by ring)
  have ht' : t ≤ Z * L η := by
    have ht' := ht.2
    rw [linCenter,show L η / (2*a.M) = (1/(2*a.M))*L η by ring] at ht'
    unfold Z
    linarith [le_abs_self C,le_mul_of_one_le_right (abs_nonneg C) hη.2.2.1]
  have h₁ := hl 0 h₀
  rw [sub_zero,abs_of_nonneg ht.1] at h₁
  have h₂ : |logRatio a j ρ η t - logRatio a j ρ η 0| ≤ D * η * L η := by
    have hη' := hη.1
    apply h₁.trans
    apply (mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ K/b*η)).trans
    unfold D
    exact le_of_eq (by ring)
  exact ⟨hb.trans_le (he j t ht),fun u hu => (hl u hu).trans
    (mul_le_mul_of_nonneg_right hs (abs_nonneg _)), h₂,h₂.trans (by linarith)⟩

variable {j : Observer} {ρ η t u : ℝ}

lemma gauge_continuous (ha : a.Valid) {I : Set ℝ}
    (h : ∀ t ∈ I, ∀ u ∈ I,
      |logRatio a j ρ η t - logRatio a j ρ η u| ≤ a.M/2 * |t-u|) :
    ContinuousOn (gauge a j ρ η) I := by
  have hl : LipschitzOnWith ⟨a.M/2,(half_pos ha.M_pos).le⟩ (logRatio a j ρ η) I := by
    apply LipschitzOnWith.of_dist_le_mul
    intro t ht u hu
    rw [Real.dist_eq,Real.dist_eq]
    exact h t ht u hu
  exact (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn.add hl.continuousOn

lemma gauge_slope (htu : t ≤ u)
    (h : |logRatio a j ρ η u - logRatio a j ρ η t| ≤ a.M/2 * |u-t|) :
    a.M/2 * (u-t) ≤ gauge a j ρ η u - gauge a j ρ η t := by
  rw [abs_of_nonneg (sub_nonneg.mpr htu)] at h
  unfold gauge
  linarith [(abs_le.mp h).1]

lemma predict_gauge (hρ : 0 < ρ) (ht : 0 < B a j η t) :
    prediction a j η t = ρ * Real.exp (gauge a j ρ η t) := by
  rw [gauge,logRatio,Real.exp_add,Real.exp_sub,Real.exp_log ht,Real.exp_log hρ,prediction,factor]
  field_simp

lemma gauge_zero (ha : a.Valid) (hρ : 0 < ρ) (he : 0 < η) (ht : 0 < B a j η t) :
    Real.sqrt η * envelope j (incident a η t) = ρ ↔ gauge a j ρ η t = 0 := by
  rw [← prediction_eq ha he, predict_gauge hρ ht]
  nth_rw 3 [← mul_one ρ]
  rw [mul_right_inj' hρ.ne', Real.exp_eq_one_iff]

end Band
end DelayedHopf
