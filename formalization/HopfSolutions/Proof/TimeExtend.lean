module

public import HopfSolutions.Proof.TimeIdentity
public import HopfSolutions.Proof.ThetaSimple
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Calculus.Deriv.Star

/-! Continuation of the exponentiated time identity away from the discrete zero sets. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Theta

variable {f g : ℂ → ℂ} {x : ℝ}

lemma power_diff (hf : Differentiable ℂ f) : Differentiable ℂ (power f) := by
  intro z
  exact (hf z).mul (differentiableAt_conj_conj_iff.mpr (hf (conj z)))

lemma real_germ {s : Set ℂ} (hf : AnalyticOnNhd ℂ f s) (hg : AnalyticOnNhd ℂ g s)
    (hs : IsPreconnected s) (hx : (x:ℂ) ∈ s) (he : ∀ᶠ y : ℝ in 𝓝 x, f y = g y) :
    EqOn f g s := by
  apply hf.eqOn_of_preconnected_of_frequently_eq hg hs hx
  have ht : Tendsto Complex.ofReal (𝓝[≠] x) (𝓝[≠] (x:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousWithinAt.tendsto,?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact fun h => hy (Complex.ofReal_injective h)
  intro h
  obtain ⟨z,hz,hn⟩ := ((he.filter_mono
    (show 𝓝[≠] x ≤ 𝓝 x from nhdsWithin_le_nhds)).and (ht.eventually h)).exists
  exact hn hz

lemma zeros_countable (hf : Differentiable ℂ f) (hn : ∃ z, f z ≠ 0) :
    {z | f z = 0}.Countable := by
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  rw [isDiscrete_iff_nhdsNE]
  intro z _
  rw [← disjoint_iff,disjoint_principal_right]
  exact nonzero_near hf hn z

lemma nonzero_connected (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    {z : ℂ} (hp : f z ≠ 0) (hq : g z ≠ 0) :
    IsPreconnected {w | f w ≠ 0 ∧ g w ≠ 0} := by
  have hc := zeros_countable (hf.mul hg) ⟨z,mul_ne_zero hp hq⟩
  have he : {w | f w ≠ 0 ∧ g w ≠ 0} = {w | (f*g) w = 0}ᶜ := by
    ext w
    simp [mul_eq_zero]
  rw [he]
  exact (hc.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected

lemma extend (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hp : f x ≠ 0) (hq : g x ≠ 0) {t : ℂ}
    (he : ∀ᶠ y : ℝ in 𝓝 x, Complex.exp (value t (f y) (g y)) = f y / g y) :
    ∀ z, f z ≠ 0 → g z ≠ 0 → Complex.exp (value t (f z) (g z)) = f z / g z := by
  let s := {w | f w ≠ 0 ∧ g w ≠ 0}
  have hs : IsOpen s :=
    (isOpen_ne_fun hf.continuous continuous_const).inter (isOpen_ne_fun hg.continuous continuous_const)
  have ha : AnalyticOnNhd ℂ (fun z => Complex.exp (value t (f z) (g z))) s := by
    apply DifferentiableOn.analyticOnNhd _ hs
    intro z hz
    have h₁ := hf z
    have h₂ := hg z
    have hr := ((h₁.pow 2).sub (h₂.pow 2)).div ((h₁.const_mul 2).mul h₂)
      (mul_ne_zero (mul_ne_zero two_ne_zero hz.1) hz.2)
    have hh := ((h₁.sub h₂).pow 3).div (h₁.mul h₂) (mul_ne_zero hz.1 hz.2)
    exact (hr.sub (hh.const_mul t)).cexp.differentiableWithinAt
  have hb : AnalyticOnNhd ℂ (fun z => f z / g z) s :=
    fun z hz => (hf.analyticAt z).div (hg.analyticAt z) hz.2
  exact fun _ h₁ h₂ => real_germ ha hb (nonzero_connected hf hg hp hq) ⟨hp,hq⟩ he ⟨h₁,h₂⟩

lemma nonconstant {τ b : ℂ} (h : 0 < τ.im) (hf : Law τ b f) (hz : ∃ z, f z = 0)
    {t : ℝ} (x : ℝ) :
    ¬ ∀ᶠ y : ℝ in 𝓝 x, 0 < ‖f y‖^2 ∧ 0 < ‖f (-y)‖^2 ∧
      blowup (‖f y‖^2) (‖f (-y)‖^2) = t := by
  intro he
  have hp := power_diff hf.diff
  have hq : Differentiable ℂ (fun z => power f (-z)) := hp.comp differentiable_id.neg
  have hr (y : ℝ) : power f (-(y:ℂ)) = ((‖f (-y)‖^2:ℝ):ℂ) := by
    rw [← Complex.ofReal_neg,power_real]
  have hx := he.self_of_nhds
  have ht : 0 < t := hx.2.2 ▸ Clock.positive hx.1.le hx.2.1.le (add_pos hx.1 hx.2.1)
  have ha : ∀ z : ℂ, power f z ≠ 0 → power f (-z) ≠ 0 →
      Complex.exp (value t (power f z) (power f (-z))) = power f z / power f (-z) := by
    refine extend hp hq (x := x) ?_ ?_ ?_
    · rw [power_real]; exact Complex.ofReal_ne_zero.mpr hx.1.ne'
    · rw [hr]; exact Complex.ofReal_ne_zero.mpr hx.2.1.ne'
    filter_upwards [he] with y hy
    rw [power_real,hr,← hy.2.2]
    exact exp_id hy.1 hy.2.1
  have hc : ∀ᶠ y : ℝ in 𝓝 x, power f y = (((1/(6*t)):ℝ):ℂ) := by
    filter_upwards [he] with y hy
    obtain ⟨Z,D,hD,hu,h1,h2⟩ := both_limits hf h y
    rw [power_real] at h1
    rw [hr] at h2
    have hh := rigidity ht hy.1 hy.2.1 hD hu h1 h2 (fun k => power f (Z k))
      (fun k => power f (-Z k)) (fun _ => rfl) (fun _ => rfl) (fun k => ha (Z k))
    have he' := hy.2.2
    rw [← hh,Slit.equal_clock hy.1] at he'
    rw [power_real,← he']
    have hpos := hy.1
    push_cast
    have hne := Complex.ofReal_ne_zero.mpr hpos.ne'
    rw [Complex.ofReal_pow] at hne
    field_simp
  obtain ⟨z,hz⟩ := hz
  have he' := real_germ (hp.differentiableOn.analyticOnNhd isOpen_univ)
    analyticOnNhd_const isPreconnected_univ (mem_univ (x:ℂ)) hc (mem_univ z)
  dsimp [power] at he'
  rw [hz,zero_mul] at he'
  exact (Complex.ofReal_ne_zero.mpr (show (1:ℝ)/(6*t) ≠ 0 by positivity)) he'.symm

end Theta
end DelayedHopf
