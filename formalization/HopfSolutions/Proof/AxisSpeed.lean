module

public import HopfSolutions.Proof.TimeIdentity
public import HopfSolutions.Proof.Speed

/-! The logarithmic speed gain for a small second input and its uniform implication at an axis. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Theta

variable {P Q K : ℝ}

lemma gain (hp : 0 < P) (hq : 0 < Q) (hs : Q < P) (hk : 0 < K)
    (he : Real.exp (K+2) * Q ≤ P) : 2*P + K*Q ≤ Clock.speed P Q := by
  have hlog := (Real.le_log_iff_exp_le (div_pos hp hq)).mpr ((le_div_iff₀ hq).mpr he)
  have ht := Clock.positive hp.le hq.le (add_pos hp hq)
  have h1 : blowup P Q * P ≤ 1 := by
    linarith [(Clock.bounds hp.le hq.le (add_pos hp hq)).2,mul_pos ht hq]
  have h2 : K * Q * blowup P Q * (P-Q)^3 ≤ K * Q * P^2 := by
    calc
      _ ≤ K * Q * blowup P Q * P^3 := by gcongr; linarith
      _ = K * Q * P^2 * (blowup P Q * P) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) h1
  have hm := mixed_id hq hs
  field_simp at hm
  have h3 : (1 - 2*P*blowup P Q)*(P-Q)^3 =
      Q * ((2*Real.log (P/Q)-3)*P^2 + (4*P-Q)*Q) := by
    linear_combination P * hm
  have h4 : K * Q * P^2 ≤ (1 - 2*P*blowup P Q)*(P-Q)^3 := by
    rw [h3,mul_comm K Q,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hq.le
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
      (by linarith : K ≤ 2*Real.log (P/Q)-3) (sq_nonneg P)) (mul_nonneg (by linarith) hq.le)
  have hh := le_of_mul_le_mul_right (h2.trans h4) (pow_pos (sub_pos.mpr hs) 3)
  rw [Clock.speed,← one_div,le_div_iff₀ ht]
  linarith

lemma axis (hp : 0 < P) : Clock.speed P 0 = 2*P := by
  rw [Clock.speed,Slit.one_clock hp,one_div,inv_inv]

lemma gain_near {P Q : ℝ → ℝ} {x : ℝ} (hp : ContinuousAt P x) (hq : ContinuousAt Q x)
    (hP : 0 < P x) (hQ : Q x = 0) (hn : ∀ y, 0 ≤ Q y) (hk : 0 < K) :
    ∀ᶠ y in 𝓝 x, 2 * P y + K * Q y ≤ Clock.speed (P y) (Q y) := by
  have he := hq.const_mul (Real.exp (K+2))
  filter_upwards [hq.tendsto.eventually_lt hp.tendsto (by rwa [hQ]),
    he.tendsto.eventually_lt hp.tendsto (by rw [hQ,mul_zero]; exact hP)] with y hy h
  have hpy := (hn y).trans_lt hy
  rcases (hn y).eq_or_lt with e|e
  · rw [← e,axis hpy,mul_zero,add_zero]
  exact gain hpy e hy hk h.le

end Theta
end DelayedHopf
