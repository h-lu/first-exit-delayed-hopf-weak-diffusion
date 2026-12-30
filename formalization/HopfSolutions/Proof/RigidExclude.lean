module

public import HopfSolutions.Proof.RigidContinue

/-! The returning logarithmic slopes exclude both continued phase identities. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Rigidity

open Theta
open Complex (I)

variable {a : Data} {τ b z c w : ℂ} {x y p ξ α : ℝ}
variable {f g P Q C T : ℂ → ℂ} {N : ℕ → ℤ} {Z : ℕ → ℂ} {D : ℕ → ℝ}

lemma exp_impossible {A B : ℝ} (hp : 0 < A) (hq : 0 < B)
    (he : Complex.exp (R A B) = (A:ℂ)/B) : A = B := by
  have ht := Clock.positive hp.le hq.le (add_pos hp hq)
  have hr : R A B = (((A^2-B^2)/(2*A*B) : ℝ) : ℂ) := by unfold R; push_cast; rfl
  have h := congrArg (fun z : ℂ => Real.log ‖z‖) he
  rw [hr,Complex.norm_exp,Complex.ofReal_re,Real.log_exp,← Complex.ofReal_div,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos hp hq)] at h
  have hh := real_id hp hq
  rw [h,sub_eq_self] at hh
  have hz := (mul_eq_zero.mp hh).resolve_left ht.ne'
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero
    ((div_eq_zero_iff.mp hz).resolve_right (mul_ne_zero hp.ne' hq.ne')))

namespace Return
variable (h : Return x P Q C Z N D)
include h

lemma live : ∀ᶠ k in atTop, Live P Q C (Z k) := by
  filter_upwards [h.first.1,h.second.1,h.both.1] with _ ha hb hc using ⟨ha,hb,hc⟩

lemma no_equal (e : Entire P Q C) (hx : Live P Q C x) (p : ℝ)
    (he : ∀ᶠ y : ℝ in 𝓝 x, flux p P Q C y + logDeriv P y = 0) : False := by
  have hm : Meromorphic (fun z => flux p P Q C z + logDeriv P z) := fun z =>
    (e.flux_mer p z).add (e.left.analyticAt z).meromorphicAt.logDeriv
  have ht := (h.flux_limit p).add h.first.2
  rw [zero_add] at ht
  apply drift_double (tendsto_nhds_unique ht (b := 0) _)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h.live] with k hk
  rw [← add_div,extend_zero hm ((e.flux_an p hx).add (analytic_log e.left hx.left)) he
    ((e.flux_an p hk).add (analytic_log e.left hk.left)),zero_div]

lemma denom_ne (e : Entire P Q C) (hn : P x ≠ Q x) (p : ℝ) :
    ∀ᶠ k in atTop, denom p P Q C (Z k) ≠ 0 := by
  filter_upwards [(h.denom_limit e.left e.right hn p).eventually_ne drift_double] with k hk
  exact fun he => hk (by rw [he,zero_div])

lemma not_identical (e : Entire P Q C) (hx : Live P Q C x)
    (hn : P x ≠ Q x) (p : ℝ) :
    ¬ ∀ᶠ y : ℝ in 𝓝 x, denom p P Q C y = 0 := by
  intro he
  obtain ⟨k,hk,hd,hv⟩ := (h.live.and ((h.distinct hn).and (h.denom_ne e hn p))).exists
  exact hv (extend_zero (e.denom_mer p) (e.denom_an p hx hn) he (e.denom_an p hk hd))

lemma forced (e : Entire P Q C) (hx : Live P Q C x) (hn : P x ≠ Q x)
    (hy : Live P Q C y) (hyn : P y ≠ Q y) (hd : denom p P Q C y ≠ 0)
    (he : ∀ᶠ w : ℝ in 𝓝 y, Complex.exp (exponent p P Q C w) = P w/Q w) :
    Complex.exp (R (P x) (Q x)) = P x/Q x := by
  have ht := (h.exponent_limit e.left e.right hx.left hx.right hn p).cexp
  have ha : AnalyticAt ℂ (fun z => P z / Q z) y :=
    (e.left.analyticAt _).div (e.right.analyticAt _) hy.right
  refine tendsto_nhds_unique ht ((h.scaled_ratio hx.right).congr' ?_)
  filter_upwards [h.live,h.distinct hn,h.denom_ne e hn p] with k hk hn' hd'
  exact (extend_meromorphic (e.exponent_mer p) e.ratio_mer
    (e.exponent_an hy hyn hd) ha he (e.exponent_an hk hn' hd')
    ((e.left.analyticAt _).div (e.right.analyticAt _) hk.right)).symm
end Return

end Rigidity
end DelayedHopf
