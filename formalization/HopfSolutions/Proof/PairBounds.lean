module

public import HopfSolutions.Proof.Alignment
public import HopfSolutions.Proof.Variation
public import HopfSolutions.Proof.Truncation

/-! Summed estimates for the finite incident polynomials after removing common growth. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Band
variable {a : Data} {C : ℝ}


def A (a : Data) (η t : ℝ) := pair a η (F a η t)

def B (a : Data) (j : Observer) (η t : ℝ) := envelope j (A a η t)

lemma A_cont (a : Data) (η t : ℝ) (i : Side) : Continuous (A a η t i) := pair_cont _ _ _ _

lemma B_zero (a : Data) (j : Observer) (η : ℝ) :
    B a j η 0 = envelope j (Cwave a η) := by
  simp only [B,A,Cwave,incident_pair,slow_zero,show F a η 0 = incidentCoeff a η (s₀ a η)
    by ext1 i; exact F_zero a η i]

lemma B_lower (ha : a.Valid) (C : ℝ) :
    ∃ k > (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∀ j t, t ∈ Icc 0 (linCenter a η+C) → k ≤ B a j η t := by
  obtain ⟨k,hk,hk'⟩ := F_lower ha C
  refine ⟨k,hk,?_⟩
  filter_upwards [hk',N_bound ha] with η he hn j t ht
  have hl := (he t ht).trans (rms_lower a hn.2.1 (F a η t))
  cases j with
  | rms => exact hl.trans_eq (rms_pair a η (F a η t))
  | peak => exact hl.trans ((obs_le _ _).trans (peak_le (A_cont a η t) rfl))

lemma sum_majorant {f : ℤ → ℂ} {g : ℤ → ℝ} {I : Finset ℤ} {K : ℝ}
    (hK : 0 ≤ K) (hg : Summable g) (hg' : ∀ n, 0 ≤ g n) (h : ∀ n ∈ I, ‖f n‖ ≤ K * g n) :
    ‖∑ n ∈ I, f n‖ ≤ K * (∑' n, g n) := by
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum h).trans
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hg.sum_le_tsum _ fun n _ => hg' n) hK

lemma A_upper (ha : a.Valid) (C : ℝ) :
    ∃ K > (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∀ t ∈ Icc 0 (linCenter a η+C), (∀ i X, ‖A a η t i X‖ ≤ K) ∧ Spatial (A a η t) K := by
  obtain ⟨U,hU,hu⟩ := F_upper ha C
  let r := rate a / 4
  have hr : 0 < r := div_pos (rate_pos ha) (by norm_num)
  let K := max 1 (max (U * ∑' j, G r j) (2 * U * ∑' j, G₁ r j))
  have hK : 0 < K := lt_max_of_lt_left zero_lt_one
  have hK₀ : U * (∑' i, G r i) ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK₁ : 2 * U * (∑' i, G₁ r i) ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K,hK,?_⟩
  filter_upwards [uniform.mp hu] with η he t ht
  constructor
  · intro i X
    apply le_trans _ hK₀
    unfold A pair poly
    apply sum_majorant hU.le (G_sum hr) (fun _ => (G_pos _ _).le)
    intro j hj
    rw [norm_mul,norm_wave,mul_one]
    exact signed_G (he t ht) i hj
  · intro i X d
    apply le_trans _ (mul_le_mul_of_nonneg_right hK₁ (abs_nonneg d))
    unfold A pair poly
    rw [← Finset.sum_sub_distrib,mul_right_comm (2*U)]
    apply sum_majorant (by positivity) (G₁_sum hr) (G₁_nonneg _)
    intro j hj
    rw [← mul_sub,norm_mul]
    apply (mul_le_mul (signed_G (he t ht) i hj) (wave_dist j X d) (norm_nonneg _)
      (mul_pos hU (G_pos _ _)).le).trans
    unfold G₁ r
    exact le_of_eq (by ring)

lemma A_lip (ha : a.Valid) (C : ℝ) :
    ∃ K > (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 (linCenter a η+C),
      ∀ u ∈ Icc 0 (linCenter a η+C), ∀ i X,
      ‖A a η t i X - A a η u i X‖ ≤ K * η * |t-u| := by
  obtain ⟨V,hV,hv⟩ := F_lip ha C
  have hr := rate_pos ha
  let r := rate a / 8
  have h : 0 < r := by unfold r; positivity
  let W := V * ∑' j, G r j
  refine ⟨max W 1, lt_max_of_lt_right zero_lt_one,?_⟩
  filter_upwards [hv, eta_small] with η hh he t ht u hu i X
  have hη := he.1
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left W 1) hη.le) (abs_nonneg _))
  unfold A pair poly W
  rw [← Finset.sum_sub_distrib,mul_right_comm V,mul_right_comm (V * η)]
  apply sum_majorant (by positivity) (G_sum h) (fun _ => (G_pos _ _).le)
  intro j hj
  rw [← sub_mul,norm_mul,norm_wave,mul_one]
  exact hh t ht u hu i j hj

lemma peak_bound {A B : Pair} (hA : ∀ i, Continuous (A i)) (hB : ∀ i, Continuous (B i))
    {d : ℝ} (h : ∀ i X, ‖A i X - B i X‖ ≤ d) :
    envelope .peak A - envelope .peak B ≤ 2*d := by
  obtain ⟨X,hX,_⟩ := peak_attained hA
  obtain ⟨_,_,hh⟩ := peak_attained hB
  rw [hX]
  linarith [hh X, (abs_le.mp ((abs_norm_sub_norm_le _ _).trans (h .plus X))).2,
    (abs_le.mp ((abs_norm_sub_norm_le _ _).trans (h .minus X))).2]

lemma B_lip (ha : a.Valid) (C : ℝ) :
    ∃ K > (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ j : Observer,
      ∀ t ∈ Icc 0 (linCenter a η+C), ∀ u ∈ Icc 0 (linCenter a η+C),
        |B a j η t - B a j η u| ≤ K * η * |t-u| := by
  obtain ⟨K,hK,h⟩ := A_lip ha C
  refine ⟨2*K,by positivity,?_⟩
  filter_upwards [h, eta_small] with η hh he j t ht u hu
  rw [mul_assoc 2, mul_assoc 2]
  cases j with
  | peak =>
    exact abs_sub_le_iff.mpr ⟨peak_bound (A_cont _ _ _) (A_cont _ _ _) (hh t ht u hu),
      by rw [abs_sub_comm t]; exact peak_bound (A_cont _ _ _) (A_cont _ _ _) (hh u hu t ht)⟩
  | rms =>
    unfold B A
    rw [← rms_pair, ← rms_pair]
    apply obs_close _ (by have := he.1; positivity)
    exact fun X => join_close _ _ (fun i => hh t ht u hu i X)

lemma B_upper (ha : a.Valid) (C : ℝ) :
    ∃ K > (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∀ j t, t ∈ Icc 0 (linCenter a η+C) → B a j η t ≤ K := by
  obtain ⟨U,hU,h⟩ := A_upper ha C
  refine ⟨2*U,by positivity,?_⟩
  filter_upwards [h] with η hh j t ht
  have hh' : B a .peak η t ≤ 2 * U := by
    obtain ⟨X,hX,_⟩ := peak_attained (A_cont a η t)
    rw [B, hX,two_mul]
    exact add_le_add ((hh t ht).1 _ _) ((hh t ht).1 _ _)
  cases j with
  | peak => exact hh'
  | rms =>
    unfold B A
    rw [← rms_pair]
    exact (obs_le _ _).trans ((peak_le (A_cont a η t) rfl).trans hh')

end Band
end DelayedHopf
