module

public import HopfSolutions.Proof.TaylorSlope

/-! Taking a spatial Taylor coefficient commutes with complex time differentiation under a uniform spatial disk bound. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Taylor

open Growth

variable {r R h C B K x y : ℝ} {n d k m : ℕ} {t z w : ℂ}
variable {f g : ℝ → ℂ} {F G : ℂ → ℂ} {I : Set ℂ} {u v : ℂ → ℝ → ℂ}


lemma quotient_limit (hr : 0 < r) (hf : ∀ s ∈ I, Disk r C (u s)) (hx : |x| ≤ r/8) :
    TendstoLocallyUniformlyOn (fun h s => quotient (u s) x h)
      (fun s => deriv (u s) x) (𝓝[≠] (0:ℝ)) I := by
  apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
  rw [Metric.tendstoUniformlyOn_iff]
  have ht : Tendsto (fun h : ℝ => |h|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (continuous_abs.continuousWithinAt (x := (0:ℝ)) (s := {(0:ℝ)}ᶜ)).tendsto
  intro ε hε
  have hl := ht.const_mul (C/(r/2)/(r/2/2))
  rw [mul_zero] at hl
  filter_upwards [ht.eventually (ge_mem_nhds (by positivity : 0 < r/8)),
    hl.eventually (gt_mem_nhds hε),self_mem_nhdsWithin] with h hh he hn s hs
  exact ((hf s hs).slope hr hx hh hn).trans_lt he

def Motion (I : Set ℂ) (r C : ℝ) (u v : ℂ → ℝ → ℂ) :=
  ∀ t ∈ I, Disk r C (u t) ∧ ∀ x : ℝ, |x| ≤ r/2 →
    HasDerivAt (fun s => u s x) (v t x) t ∧ AnalyticAt ℝ (v t) x

lemma Motion.next (h : Motion I r C u v) (hr : 0 < r) (ho : IsOpen I) :
    Motion I (r/4) (C/(r/2)) (fun s => deriv (u s)) (fun s => deriv (v s)) := by
  intro t ht
  refine ⟨((h t ht).1.deriv_bound hr).mono (by linarith) le_rfl,?_⟩
  intro x hx
  have hx' : |x| ≤ r/2 := by linarith
  have hv := (h t ht).2 x hx'
  refine ⟨?_,hv.2.deriv⟩
  let Q (w : ℝ) (s : ℂ) := quotient (u s) x w
  let f (s) := deriv (u s) x
  have h₁ : ∀ᶠ w in 𝓝[≠] (0:ℝ), ∀ s ∈ I, HasDerivAt (Q w) (quotient (v s) x w) s := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℝ) (by positivity : 0 < r/8))] with w hw s hs
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] at hw
    have hp : |x+w| ≤ r/2 := (abs_add_le ..).trans (by linarith)
    exact (((h s hs).2 _ hp).1.sub ((h s hs).2 x hx').1).const_mul _
  have h₂ : ∀ᶠ w in 𝓝[≠] (0:ℝ), DifferentiableOn ℂ (Q w) I :=
    h₁.mono fun _ hw s hs => (hw s hs).differentiableAt.differentiableWithinAt
  have h₃ : TendstoLocallyUniformlyOn Q f (𝓝[≠] 0) I :=
    quotient_limit hr (fun s hs => (h s hs).1) (by linarith)
  have h₄ := ((h₃.differentiableOn h₂ ho).differentiableAt (ho.mem_nhds ht)).hasDerivAt
  have h₅ : Tendsto (fun w => quotient (v t) x w) (𝓝[≠] 0) (𝓝 (deriv (v t) x)) := by
    have he := hasDerivAt_iff_tendsto_slope_zero.mp hv.2.differentiableAt.hasDerivAt
    simp only [Complex.real_smul,Complex.ofReal_inv] at he
    exact he
  have h₆ := (h₃.deriv h₂ ho).tendsto_at ht
  have he : deriv f t = deriv (v t) x := tendsto_nhds_unique h₆
    (h₅.congr' (h₁.mono fun _ hw => (hw t ht).deriv.symm))
  rw [he] at h₄
  exact h₄

theorem Motion.coefficient (h : Motion I r C u v) (hr : 0 < r) (ho : IsOpen I)
    (ht : t ∈ I) (d : ℕ) :
    HasDerivAt (fun s => coef (u s) d) (coef (v t) d) t := by
  suffices HasDerivAt (fun s => iteratedDeriv d (u s) 0) (iteratedDeriv d (v t) 0) t from
    this.div_const (d.factorial:ℂ)
  induction d generalizing r C u v with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact ((h t ht).2 0 (by simpa using (half_pos hr).le)).1
  | succ d ih =>
    simp only [iteratedDeriv_succ']
    exact ih (h.next hr ho) (by positivity)

end Taylor
end DelayedHopf
