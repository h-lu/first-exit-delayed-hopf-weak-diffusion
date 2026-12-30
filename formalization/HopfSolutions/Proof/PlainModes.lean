module

public import HopfSolutions.Proof.ModePrice

/-! Uniform comparison of the amplified analytic forcing with the incident packet. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Contour


variable {a : Data} {b e η α γ : ℝ} {z : ℂ}
def base (a : Data) (j : ℤ) := Real.exp (-a.σ*|(j:ℝ)|)/(1+|(j:ℝ)|)^3
def P (a : Data) (η : ℝ) (j : ℤ) := η^2*base a j
def D (a : Data) (η : ℝ) (j : ℤ) := Real.exp (-a.σ*|Initial.gap a η j|)
def F (a : Data) (η b : ℝ) (z : ℂ) := scale a η b (price a) z

lemma base_pos (a : Data) (j : ℤ) : 0 < base a j := by unfold base; positivity
lemma P_pos (he : 0 < η) (a : Data) (j : ℤ) : 0 < P a η j :=
  mul_pos (sq_pos_of_pos he) (base_pos a j)
lemma D_pos (a : Data) (η : ℝ) (j : ℤ) : 0 < D a η j := Real.exp_pos _
lemma F_pos (he : 0 < η) (a : Data) (b : ℝ) (z : ℂ) : 0 < F a η b z :=
  scale_pos he ..

lemma high_freq (ha : a.Valid) (he : 0 < η) (j : ℤ) (hj : omega a η j ≤ 1/2) :
    1/(1+|(j:ℝ)|) ≤ 2*Real.sqrt a.D*η^2 := by
  have hd := Real.sqrt_pos.mpr ha.D_pos
  have hs : (2*Real.sqrt a.D*η^2*|(j:ℝ)|)^2 ≥ 1^2 := by
    rw [mul_pow,sq_abs,mul_pow,mul_pow,Real.sq_sqrt ha.D_pos.le]
    unfold omega eps at hj
    linarith only [hj]
  have hh := le_of_sq_le_sq hs (by positivity)
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [hh,show 0 ≤ 2*Real.sqrt a.D*η^2 by positivity]

lemma high_P (ha : a.Valid) (he : 0 < η) (j : ℤ) (hj : omega a η j ≤ 1/2) :
    P a η j ≤ (2*Real.sqrt a.D)^3 * (η^8 * Real.exp (-a.σ*|(j:ℝ)|)) := by
  have h := pow_le_pow_left₀ (by positivity) (high_freq ha he j hj) 3
  rw [P,base,div_eq_mul_one_div]
  rw [div_pow,one_pow] at h
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
    (sq_nonneg _)).trans_eq
  ring

lemma source_P (a : Data) (η : ℝ) (j : ℤ) :
    η^2*fhat a j = a.μ * P a η j * (1/(1+|(j:ℝ)|)) := by
  unfold P base fhat
  field_simp

def modeCost (a : Data) (H : ℝ) := Real.exp (price a*H+price a^2/(4*loss a))

lemma plain_amplified (ha : a.Valid) {B : ℝ} (hB : 0 < B) :
    ∃ C > (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ e : ℝ, ∀ z ∈ wedge a (slow a η B) e,
      ∀ j : ℤ, ∀ α γ : ℝ, Tilt a α γ → V (omega a η j) z = α*U a (omega a η j) z + γ →
      0 ≤ rate α γ (U a (omega a η j) z) →
      P a η j * Real.exp (peak a (omega a η j) z α γ / eps η) ≤
        C * F a η (slow a η B) z * D a η j := by
  obtain ⟨H,hH,hh⟩ := center_shift ha B
  obtain ⟨K,hK,hk⟩ := apex_budget ha hB
  let R := (2*Real.sqrt a.D)^3
  have hR : 0 < R := by have := ha.D_pos; unfold R; positivity
  have hm : 0 < modeCost a H := Real.exp_pos _
  refine ⟨R*K*modeCost a H,by positivity,?_⟩
  filter_upwards [hh,hk,opening ha B,size_N ha,eta_small]
    with η hs hu hb hn he e z hz j α γ h hv hr
  let b := slow a η B
  have hη := he.1
  have hj : omega a η j ≤ 1/2 := le_of_not_gt fun ht =>
    (not_lt.mpr hr) ((low_rate ha h hv hz hb.small ht.le).trans_lt
      (neg_neg_of_pos (lowRate_pos ha)))
  have hi := Real.exp_le_exp.mpr (source_price ha hη hb hz hn.1 hn.2.2 hs j h hv hr)
  simp only [sub_eq_add_neg,Real.exp_add,← neg_mul] at hi
  have ht := mul_le_mul_of_nonneg_right (high_P ha hη j hj)
    (Real.exp_pos (peak a (omega a η j) z α γ / eps η)).le
  refine ht.trans ?_
  rw [mul_assoc,mul_assoc]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi
    (by positivity : 0 ≤ η^8)) hR.le).trans ?_
  have hg := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hu
      (mul_nonneg (mul_nonneg (Real.exp_pos (exponent a η b (price a) z)).le (D_pos a η j).le) hm.le))
    hR.le
  unfold b D modeCost R at hg
  unfold R F scale D modeCost
  simp only [Real.exp_add] at hg ⊢
  convert hg using 1 <;> ring

end Contour
end DelayedHopf
