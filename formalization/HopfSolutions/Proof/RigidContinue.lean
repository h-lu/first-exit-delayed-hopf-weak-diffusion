module

public import HopfSolutions.Proof.RigidRates

/-! Continuation on the common regular set of meromorphic functions. -/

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

lemma complex_germ (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (he : ∀ᶠ y : ℝ in 𝓝 x, f y = g y) : f =ᶠ[𝓝 (x:ℂ)] g := by
  obtain ⟨r,hr,hm⟩ := Metric.mem_nhds_iff.mp
    (hf.eventually_analyticAt.and hg.eventually_analyticAt)
  have h₁ : AnalyticOnNhd ℂ f (Metric.ball (x:ℂ) r) := fun _ hz => (hm hz).1
  have h₂ : AnalyticOnNhd ℂ g (Metric.ball (x:ℂ) r) := fun _ hz => (hm hz).2
  have h := real_germ h₁ h₂ (convex_ball _ _).isPreconnected (Metric.mem_ball_self hr) he
  filter_upwards [Metric.ball_mem_nhds (x:ℂ) hr] with z hz using h hz

lemma log_agree {z : ℂ} (he : f =ᶠ[𝓝 z] g) : logDeriv f z = logDeriv g z := by
  rw [logDeriv_apply,logDeriv_apply,he.deriv_eq,he.eq_of_nhds]

lemma extend_meromorphic (hf : Meromorphic f) (hg : Meromorphic g)
    (h₁ : AnalyticAt ℂ f x) (h₂ : AnalyticAt ℂ g x)
    (he : ∀ᶠ y : ℝ in 𝓝 x, Complex.exp (f y) = g y)
    (ha : AnalyticAt ℂ f z) (hb : AnalyticAt ℂ g z) :
    Complex.exp (f z) = g z := by
  let s := {w | AnalyticAt ℂ f w ∧ AnalyticAt ℂ g w}
  have hc : sᶜ.Countable := by
    simpa only [s,← Set.compl_inter,Set.ofPred_and] using
      hf.countable_compl_analyticAt.union hg.countable_compl_analyticAt
  have hs : IsPreconnected s := by
    simpa using (hc.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected
  have h₃ : AnalyticOnNhd ℂ (Complex.exp ∘ f) s := fun _ hz => hz.1.cexp
  have h₄ : AnalyticOnNhd ℂ g s := fun _ hz => hz.2
  exact real_germ h₃ h₄ hs ⟨h₁,h₂⟩ he ⟨ha,hb⟩

lemma extend_zero (hf : Meromorphic f) (h₁ : AnalyticAt ℂ f x)
    (he : ∀ᶠ y : ℝ in 𝓝 x, f y = 0)
    (ha : AnalyticAt ℂ f z) : f z = 0 := by
  let s := {w | AnalyticAt ℂ f w}
  have hs : IsPreconnected s := by
    simpa [s] using (hf.countable_compl_analyticAt.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected
  have h₃ : AnalyticOnNhd ℂ f s := fun _ hz => hz
  have h₄ : AnalyticOnNhd ℂ (fun _ => (0:ℂ)) s := fun _ _ => analyticAt_const
  exact real_germ h₃ h₄ hs h₁ he ha


structure Entire (P Q C : ℂ → ℂ) : Prop where
  left : Differentiable ℂ P
  right : Differentiable ℂ Q
  both : Differentiable ℂ C

structure Live (P Q C : ℂ → ℂ) (z : ℂ) : Prop where
  left : P z ≠ 0
  right : Q z ≠ 0
  both : C z ≠ 0

lemma mero_const (c : ℂ) : MeromorphicAt (fun _ : ℂ => c) z :=
  analyticAt_const.meromorphicAt

namespace Entire
variable (e : Entire P Q C)
include e

lemma ratio_mer : Meromorphic (fun z => P z/Q z) := fun z =>
  (e.left.analyticAt z).meromorphicAt.div (e.right.analyticAt z).meromorphicAt

lemma flux_mer (p : ℝ) : Meromorphic (flux p P Q C) := fun z =>
  ((((e.left.analyticAt z).meromorphicAt.logDeriv.add
    (e.right.analyticAt z).meromorphicAt.logDeriv).sub
    ((mero_const 2).mul (e.both.analyticAt z).meromorphicAt.logDeriv))).div
      (mero_const (coeff p))

lemma denom_mer (p : ℝ) : Meromorphic (denom p P Q C) := fun z =>
  (((e.flux_mer p z).add ((mero_const 3).mul
    ((e.left.sub e.right).analyticAt z).meromorphicAt.logDeriv)).sub
    (e.left.analyticAt z).meromorphicAt.logDeriv).sub
    (e.right.analyticAt z).meromorphicAt.logDeriv

lemma exponent_mer (p : ℝ) : Meromorphic (exponent p P Q C) := by
  intro z
  have hl := (e.left.analyticAt z).meromorphicAt
  have hr := (e.right.analyticAt z).meromorphicAt
  have hd := ((mero_const 2).mul hl).mul hr
  exact (((hl.pow 2).sub (hr.pow 2)).div hd).sub
    (((((hl.sub hr).pow 2).div hd).mul (hl.logDeriv.sub hr.logDeriv)).div (e.denom_mer p z))

lemma flux_an (p : ℝ) (h : Live P Q C z) : AnalyticAt ℂ (flux p P Q C) z :=
  (((analytic_log e.left h.left).add (analytic_log e.right h.right)).sub
    (analyticAt_const.mul (analytic_log e.both h.both))).div_const

lemma denom_an (p : ℝ) (h : Live P Q C z) (hn : P z ≠ Q z) :
    AnalyticAt ℂ (denom p P Q C) z :=
  ((((e.flux_an p h).add (analyticAt_const.mul
    (analytic_log (e.left.sub e.right) (sub_ne_zero.mpr hn)))).sub
    (analytic_log e.left h.left)).sub (analytic_log e.right h.right))

lemma exponent_an (h : Live P Q C z) (hn : P z ≠ Q z) (hd : denom p P Q C z ≠ 0) :
    AnalyticAt ℂ (exponent p P Q C) z := by
  have hl := e.left.analyticAt z
  have hr := e.right.analyticAt z
  have hq : AnalyticAt ℂ (fun z => 2*P z*Q z) z := (analyticAt_const.mul hl).mul hr
  have hm := mul_ne_zero (mul_ne_zero two_ne_zero h.left) h.right
  exact (((hl.pow 2).sub (hr.pow 2)).div hq hm).sub
    (((((hl.sub hr).pow 2).div hq hm).mul
      ((analytic_log e.left h.left).sub (analytic_log e.right h.right))).div
        (e.denom_an p h hn) hd)
end Entire

end Rigidity
end DelayedHopf
