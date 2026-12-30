module

public import HopfSolutions.Proof.ClockGerm
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Positive-order derivatives in complex and real germs and their stability under locally uniform limits. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Geometry

variable {f : ℂ → ℂ} {z : ℂ}

lemma iter_analytic (hf : AnalyticAt ℂ f z) (n : ℕ) :
    AnalyticAt ℂ (iteratedDeriv n f) z := by
  induction n with
  | zero => simpa using hf
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

lemma nonflat (hf : AnalyticAt ℂ f z) (hn : ¬ ∀ᶠ w in 𝓝 z, f w = f z) :
    ∃ n : ℕ, 0 < n ∧ iteratedDeriv n f z ≠ 0 := by
  let F := fun w => -f z + f w
  have hF : AnalyticAt ℂ F z := analyticAt_const.add hf
  have ht : analyticOrderAt F z ≠ ⊤ := by
    rw [ne_eq,analyticOrderAt_eq_top]
    exact fun h => hn (h.mono fun w hw => by unfold F at hw; linear_combination hw)
  obtain ⟨n,h⟩ := ENat.ne_top_iff_exists.mp ht
  have hh := ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hF).mp h.symm).2
  have h0 : 0 < n := by
    by_contra! h
    have hn := Nat.eq_zero_of_le_zero h
    simp [hn,F] at hh
  unfold F at hh
  rw [iteratedDeriv_const_add h0] at hh
  exact ⟨n,h0,hh⟩

lemma restriction {x : ℝ} {g : ℝ → ℝ} (hf : AnalyticAt ℂ f (x:ℂ))
    (he : ∀ᶠ y : ℝ in 𝓝 x, f y = g y) (j : ℕ) :
    ∀ᶠ y : ℝ in 𝓝 x, iteratedDeriv j f y = iteratedDeriv j g y := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using he
  | succ j ih =>
    rw [iteratedDeriv_succ,iteratedDeriv_succ]
    have hh := Complex.continuous_ofReal.continuousAt.tendsto.eventually
      (iter_analytic hf j).eventually_analyticAt
    filter_upwards [eventually_eventually_nhds.mpr ih,hh] with y hy ha
    have hd := ha.differentiableAt.hasDerivAt
    have hr : HasDerivAt (iteratedDeriv j g) (deriv (iteratedDeriv j f) y).re y := by
      apply hd.real_of_complex.congr_of_eventuallyEq
      filter_upwards [hy] with u hu
      rw [hu,Complex.ofReal_re]
    rw [hr.deriv]
    exact (hd.comp_ofReal.congr_of_eventuallyEq (f₁ := fun x => Complex.ofReal (iteratedDeriv j g x))
      (hy.mono fun _ hu => hu.symm)).unique hr.ofReal_comp

lemma smooth_restriction {x : ℝ} {g : ℝ → ℝ} (hf : AnalyticAt ℂ f (x:ℂ))
    (he : ∀ᶠ y : ℝ in 𝓝 x, f y = g y) (j : ℕ) :
    DifferentiableAt ℝ (iteratedDeriv j g) x := by
  have h := (iter_analytic hf j).differentiableAt.hasDerivAt.real_of_complex
  refine (h.congr_of_eventuallyEq ?_).differentiableAt
  filter_upwards [restriction hf he j] with y hy
  rw [hy,Complex.ofReal_re]

lemma iter_limit {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : TendstoLocallyUniformlyOn F f l U)
    (ha : ∀ᶠ i in l, AnalyticOnNhd ℂ (F i) U) (n : ℕ) :
    TendstoLocallyUniformlyOn (fun i => iteratedDeriv n (F i)) (iteratedDeriv n f) l U := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ n ih =>
    simp only [iteratedDeriv_succ]
    exact ih.deriv (ha.mono fun i hi z hz =>
      (iter_analytic (hi z hz) n).differentiableAt.differentiableWithinAt) hU

end Geometry
end DelayedHopf
