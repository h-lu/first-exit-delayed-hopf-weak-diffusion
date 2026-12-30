module

public import HopfSolutions.Proof.ThetaShift
public import HopfSolutions.Proof.SimplePole

/-! The real product-time identity and its exponential form, including equal positive arguments. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Theta

open Hyperbolic

def R (p q : ℂ) := (p^2 - q^2) / (2*p*q)
def H (p q : ℂ) := (p - q)^3 / (p*q)
def value (t p q : ℂ) := R p q - t * H p q

variable {P Q : ℝ}

lemma mixed_id (hq : 0 < Q) (h : Q < P) :
    (P^2-Q^2) / (2*P*Q) - blowup P Q * ((P-Q)^3/(P*Q)) = Real.log (P/Q) := by
  have hp := hq.trans h
  have hj := J_pos hq h
  have hd := sub_pos.mpr h
  have hl : Real.log (P/Q) = 2 * start P Q := by
    apply Real.exp_injective
    rw [Real.exp_log (div_pos hp hq),two_mul,Real.exp_add,start_exp hq h]
    field_simp
    nlinarith [J_sq hq h]
  have hs : Real.sinh (2*start P Q) = (P^2-Q^2)/(2*P*Q) := by
    rw [Real.sinh_eq,two_mul,neg_add,Real.exp_add,Real.exp_add,start_exp hq h,start_neg hq h]
    field_simp
    rw [J_sq hq h]
  rw [hl,mixed_clock hq h,hs,scale,J_sq hq h]
  field_simp
  ring

lemma real_id (hp : 0 < P) (hq : 0 < Q) :
    (P^2-Q^2) / (2*P*Q) - blowup P Q * ((P-Q)^3/(P*Q)) = Real.log (P/Q) := by
  rcases lt_trichotomy Q P with h|h|h
  · exact mixed_id hq h
  · subst Q
    simp [hp.ne']
  have hm := mixed_id hp h
  rw [Slit.blowup_comm] at hm
  rw [Real.log_div hp.ne' hq.ne']
  rw [Real.log_div hq.ne' hp.ne'] at hm
  rw [show 2*Q*P = 2*P*Q by ring,mul_comm Q P,
    show Q^2-P^2 = -(P^2-Q^2) by ring,show (Q-P)^3 = -(P-Q)^3 by ring,
    neg_div,neg_div] at hm
  linarith

lemma exp_id (hp : 0 < P) (hq : 0 < Q) :
    Complex.exp (value (blowup P Q) P Q) = P / (Q:ℂ) := by
  have h : value (blowup P Q) P Q = (Real.log (P/Q):ℂ) := by
    unfold value R H
    exact_mod_cast real_id hp hq
  rw [h,← Complex.ofReal_exp,Real.exp_log (div_pos hp hq),Complex.ofReal_div]

lemma scale_identity {D t : ℝ} {p q : ℂ} (hd : 0 < D) (hp : p ≠ 0) (hq : q ≠ 0)
    (he : Complex.exp (value t ((D:ℂ)*p) ((D:ℂ)*q)) = (D:ℂ)*p/(D*q)) :
    (R p q).re / D - Real.log ‖p/q‖ / D = t * (H p q).re := by
  have hn := Complex.ofReal_ne_zero.mpr hd.ne'
  have hr : R (D*p) (D*q) = R p q := by unfold R; field_simp
  have hh : H (D*p) (D*q) = D * H p q := by
    unfold H
    rw [← mul_sub,mul_pow]
    field_simp
  have hl := congrArg (fun z : ℂ => Real.log ‖z‖) he
  dsimp only [value] at hl
  rw [Complex.norm_exp,Real.log_exp,hr,hh,mul_div_mul_left _ _ hn,
    Complex.sub_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re,
    Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re] at hl
  field_simp
  linarith

lemma rigidity {p q : ℕ → ℂ} {D : ℕ → ℝ} {t : ℝ} (ht : 0 < t)
    (hP : 0 < P) (hQ : 0 < Q) (hd : ∀ k, 0 < D k) (hu : Tendsto D atTop atTop)
    (hp : Tendsto p atTop (𝓝 (P:ℂ))) (hq : Tendsto q atTop (𝓝 (Q:ℂ)))
    (hp' : ℕ → ℂ) (hq' : ℕ → ℂ) (ha : ∀ k, p k = hp' k / D k) (hb : ∀ k, q k = hq' k / D k)
    (he' : ∀ k, hp' k ≠ 0 → hq' k ≠ 0 →
      Complex.exp (value t (hp' k) (hq' k)) = hp' k / hq' k) : P = Q := by
  have hpn := Complex.ofReal_ne_zero.mpr hP.ne'
  have hqn := Complex.ofReal_ne_zero.mpr hQ.ne'
  have hr : Tendsto (fun k => R (p k) (q k)) atTop (𝓝 (R P Q)) :=
    ((hp.pow 2).sub (hq.pow 2)).div ((hp.const_mul 2).mul hq)
      (mul_ne_zero (mul_ne_zero two_ne_zero hpn) hqn)
  have hh : Tendsto (fun k => H (p k) (q k)) atTop (𝓝 (H P Q)) :=
    ((hp.sub hq).pow 3).div (hp.mul hq) (mul_ne_zero hpn hqn)
  have hl := ((hp.div hq hqn).norm.log (norm_ne_zero_iff.mpr (div_ne_zero hpn hqn))).div_atTop hu
  have h0 := ((Complex.continuous_re.continuousAt.tendsto.comp hr).div_atTop hu).sub hl
  rw [sub_zero] at h0
  have ht' : Tendsto (fun k => t*(H (p k) (q k)).re) atTop (𝓝 0) := by
    apply h0.congr'
    filter_upwards [hp.eventually_ne hpn,hq.eventually_ne hqn] with k hk hj
    apply scale_identity (hd k) hk hj
    have hd' := Complex.ofReal_ne_zero.mpr (hd k).ne'
    have hx : hp' k = (D k:ℂ) * p k := by rw [ha k,mul_div_cancel₀ _ hd']
    have hy : hq' k = (D k:ℂ) * q k := by rw [hb k,mul_div_cancel₀ _ hd']
    rw [← hx,← hy]
    exact he' k (hx.symm ▸ mul_ne_zero hd' hk) (hy.symm ▸ mul_ne_zero hd' hj)
  have hv := tendsto_nhds_unique
    ((Complex.continuous_re.continuousAt.tendsto.comp hh).const_mul t) ht'
  have hz := (mul_eq_zero.mp hv).resolve_left ht.ne'
  have hc : H P Q = (((P-Q)^3/(P*Q):ℝ):ℂ) := by unfold H; push_cast; rfl
  rw [hc,Complex.ofReal_re] at hz
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero
    ((div_eq_zero_iff.mp hz).resolve_right (mul_ne_zero hP.ne' hQ.ne')))

end Theta
end DelayedHopf
