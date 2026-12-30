module

public import HopfSolutions.Proof.DriftSlope

/-! The normalized odd system satisfies the weaker origin estimate from inversion. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Drift

open Bromwich
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {x y v t s r α ν B C D L K : ℝ} {w b c z : ℂ} {n : ℤ}
variable {P Q R S : Spectrum} {f g : ℝ → ℂ} {F G : ℝ → E}

open Arc

lemma pow_le_rate (hx : x ∈ Icc (0:ℝ) 1) : pow7 x ≤ baseRate x := by
  rw [← rate_sq hx.1]
  exact mul_le_of_le_one_right (rate_nn hx.1) (rate_le hx)

lemma ent_rate (hx : x ∈ Icc (0:ℝ) 1) (he : x^2*(1+|Real.log x|^2) ≤ pow7 x) :
    ‖(ent x:ℂ)‖ ≤ baseRate x := by
  rw [Complex.norm_real,Real.norm_eq_abs,ent]
  apply le_of_sq_le_sq _ (rate_nn hx.1)
  rw [sq_abs,mul_pow,pow_two (baseRate x),rate_sq hx.1]
  rw [sq_abs] at he
  nlinarith only [he,sq_nonneg x]

lemma canonical_close {i : Side} (h : Candidate w i P Q) : Close P := by
  obtain ⟨B,hB,hd⟩ := power_bound h.start h.parity h.cont
  refine ⟨B+‖slope w i‖+2*‖ell w‖+1,by positivity,?_⟩
  filter_upwards [small,pow7_eventually] with x hx he
  have hx' := Ioo_subset_Icc_self hx
  refine (norm_sub_le_norm_sub_add_norm_sub _ (origin w i x) _).trans ?_
  have ha := (hd x hx').trans (mul_le_mul_of_nonneg_left (pow_le_rate hx') hB)
  have hb : ‖origin w i x-e‖ ≤ baseRate x*‖slope w i‖+‖ell w‖*baseRate x*2 := by
    rw [origin,start,add_assoc,add_sub_cancel_left]
    apply (norm_add_le ..).trans
    rw [norm_smul,norm_smul,e_norm,norm_mul,Complex.norm_real,Real.norm_of_nonneg hx'.1]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_rate hx') (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ent_rate hx' he)
        (norm_nonneg _)) (by norm_num))
  linarith only [ha,hb,rate_nn hx'.1]

lemma canonical {i : Side} (hw : ‖w‖ = 1) (h : Candidate w i P Q) :
    Weak (channel w i) P Q := by
  refine ⟨unit_channel hw i,h.cont,h.cont',h.parity,h.zero,canonical_close h,?_⟩
  intro x hx n hn
  rw [h.eqn x hx n hn,triple_eq h.cont h.cont' ⟨hx.1.le,hx.2⟩]

def tilt (z : ℂ) (P : Spectrum) (x : ℝ) := Complex.exp (z*x) • P x

lemma tilt_leading (h : Weak w P Q) (z : ℂ) : Leading (tilt z P) P z := by
  obtain ⟨B,hB,hh⟩ := h.near
  let M := Real.exp (‖z‖*1.0001)
  have hm : 0 < M := Real.exp_pos _
  refine ⟨M*‖z‖^2*2+M*‖z‖*B,by positivity,?_⟩
  filter_upwards [small,hh] with x hx hc
  have hi : Small x := ⟨hx.1.le,hx.2.trans (by norm_num)⟩
  have hx' := Ioo_subset_Icc_self hx
  have hv : ‖(x:ℂ)‖ ≤ x := by rw [Complex.norm_real,Real.norm_of_nonneg hx.1.le]
  have ha : ‖second z x‖ ≤ M*‖z‖^2*pow7 x := by
    apply ((rate_second hi (le_refl ‖z‖) le_rfl).val _ hv).trans
    rw [← rate_sq hx.1.le,← pow_two]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le (le_rate hx') 2) (by positivity)
  have hb := (rate_drift hi (le_refl ‖z‖) le_rfl).val _ hv
  have he : tilt z P x-P x-(z*x) • e =
      second z x • e + drift z x • (P x-e) := by
    simp only [tilt,second,drift,Arc.factor,smul_sub,sub_smul,one_smul]
    abel
  rw [he]
  apply (norm_add_le ..).trans
  rw [norm_smul,e_norm,norm_smul]
  have hc' := mul_le_mul_of_nonneg_left (le_rate hx') (show 0 ≤ M*‖z‖ by positivity)
  have hn := rate_nn hx.1.le
  refine (add_le_add (mul_le_mul_of_nonneg_right ha (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul (hb.trans hc') hc (norm_nonneg _) (by positivity))).trans_eq ?_
  rw [← rate_sq hx.1.le]
  ring

end Drift
end DelayedHopf
