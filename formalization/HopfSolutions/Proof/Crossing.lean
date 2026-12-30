module

public import HopfSolutions.Proof.BandRoot

/-! From a uniform field comparison to a quantitative bracket for the first contact. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Band
variable {a : Data} {C : ℝ}


lemma exp_early {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) : Real.exp (-x) ≤ 1 - x / 2 := by
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have h : 0 ≤ 1 - x / 2 := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) h)
  nlinarith

variable {j : Observer} {ρ η R D t v K d : ℝ}

lemma Control.earlier (hρ : 0 < ρ) (ha : a.Valid) (h : Control a j ρ η R D)
    (ht : t ∈ times a η R) (he : gauge a j ρ η t = 0)
    (hd : 0 ≤ d) (h1 : a.M/2*d ≤ 1) (hK : K * η^2 < ρ * (a.M/2*d) / 2)
    (hv : v ∈ times a η R) (hv' : v ≤ t-d) :
    prediction a j η v + K * η^2 < ρ := by
  have hm := half_pos ha.M_pos
  have hs := gauge_slope (by linarith : v ≤ t) (h.lip t ht v hv)
  have hg : gauge a j ρ η v ≤ -(a.M/2*d) := by
    linarith [mul_le_mul_of_nonneg_left (by linarith : d ≤ t-v) hm.le]
  have hx := (Real.exp_le_exp.mpr hg).trans (exp_early (mul_nonneg hm.le hd) h1)
  rw [predict_gauge hρ (h.lower v hv)]
  linarith [mul_le_mul_of_nonneg_left hx hρ.le]

lemma Control.later (hρ : 0 < ρ) (h : Control a j ρ η R D)
    (ht : t ∈ times a η R) (he : gauge a j ρ η t = 0)
    (hd : 0 ≤ d) (hK : K * η^2 < ρ * (a.M/2*d) / 2)
    (hv : t+d ∈ times a η R) (hz : 0 ≤ K) :
    ρ < prediction a j η (t+d) - K * η^2 := by
  have hs := gauge_slope (by linarith : t ≤ t+d) (h.lip _ hv t ht)
  have hg : a.M/2*d ≤ gauge a j ρ η (t+d) := by linarith
  rw [predict_gauge hρ (h.lower _ hv)]
  have ha : a.M/2*d ≤ Real.exp (gauge a j ρ η (t+d)) - 1 := by
    linarith [Real.add_one_le_exp (gauge a j ρ η (t+d))]
  have hh := mul_le_mul_of_nonneg_left ha hρ.le
  linarith [mul_nonneg hz (sq_nonneg η)]

lemma slow_of_ge (a : Data) {r t η : ℝ} (he : 0 < η)
    (hr : s₀ a η ≤ r) (ht : r ≤ slow a η t) :
    ∃ v ∈ Icc 0 t, r = slow a η v := by
  let v := (r - s₀ a η) / η ^ 3
  have hv : r = slow a η v := by unfold slow v; field_simp; ring
  refine ⟨v,⟨div_nonneg (sub_nonneg.mpr hr) (pow_pos he _).le,?_⟩,hv⟩
  exact (slow_mono he).le_iff_le.mp (hv.ge.trans ht)

lemma Control.hit (ha : a.Valid) (hρ : 0 < ρ) (h : Control a j ρ η R D)
    (ht : |t - linCenter a η| ≤ R) (he : gauge a j ρ η t = 0)
    (hd : 0 ≤ d) (hd' : d ≤ 1) (h1 : a.M/2*d ≤ 1)
    (hz : 0 ≤ K) (hK : K * η^2 < ρ * (a.M/2*d) / 2)
    (hw : ∀ v ∈ times a η R, slow a η v ∈ a.window ∧ a.p ≤ slow a η v)
    {u : Trajectory} (hu : Mild a η 0 u)
    (hi : ∀ r ∈ a.window, r ≤ s₀ a η → ‖u r‖ < ρ)
    (hc : ∀ v ∈ times a η R, |observe j u (slow a η v) - prediction a j η v| ≤ K * η^2) :
    ∃ s, First a j u ρ s ∧ |s - slow a η t| ≤ η^3 * d ∧
      |s - slow a η (linCenter a η)| ≤ (R+1) * η^3 := by
  have ht' := h.mem ht
  obtain ⟨hl,hr⟩ := abs_le.mp ht
  have hL : t-d ∈ times a η R := ⟨by linarith [h.large],by linarith⟩
  have hR : t+d ∈ times a η R := ⟨by linarith [h.large],by linarith⟩
  have hinit := ha.p_pos.le.trans (hw _ hL).2
  have horder := (slow_mono (a := a) h.pos).monotone (by linarith : t-d ≤ t+d)
  have hbefore (r : ℝ) (hr : r ∈ Icc 0 (slow a η (t-d))) : observe j u r < ρ := by
    rcases le_total r (s₀ a η) with hs|hs
    · have hrw : r ∈ a.window := Icc_subset_Icc ha.zero_mem.1 (hw _ hL).1.2 hr
      rw [observe_eq]
      exact (obs_le j _).trans_lt (hi r hrw hs)
    obtain ⟨v,hv,rfl⟩ := slow_of_ge a h.pos hs hr.2
    have hv' : v ∈ times a η R := ⟨hv.1,hv.2.trans hL.2⟩
    linarith [(abs_le.mp (hc v hv')).2,h.earlier hρ ha ht' he hd h1 hK hv' hv.2]
  have hafter : ρ ≤ observe j u (slow a η (t+d)) := by
    linarith [(abs_le.mp (hc _ hR)).1,h.later hρ ht' he hd hK hR hz]
  obtain ⟨s,hf,hs,hs'⟩ := First.bracket ha hu.1 hinit horder (hw _ hR).1 hbefore hafter
  have herr : |s - slow a η t| ≤ η^3*d := by
    rw [abs_le]
    unfold slow at *
    constructor <;> linarith
  refine ⟨s,hf,herr,?_⟩
  apply (abs_sub_le _ (slow a η t) _).trans
  rw [slow_diff a h.pos]
  have hη := pow_pos h.pos 3
  linarith [mul_le_mul_of_nonneg_left hd' hη.le,mul_le_mul_of_nonneg_left ht hη.le]

end Band
end DelayedHopf
