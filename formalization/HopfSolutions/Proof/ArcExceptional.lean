module

public import HopfSolutions.Proof.ArcConjugation

/-! Real analyticity, isolation of the exceptional values and the exact noncancellation test. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


open EvenFlow
variable {p : ℝ}

def gap (p : ℝ) :=
  ‖Limit 1 0 (arc p)‖^2 - Real.exp (2*π*p)*‖Limit 0 1 (arc p)‖^2

lemma limit_analytic (hp : |p| ≤ 1) (h k : ℂ) :
    AnalyticAt ℝ (fun t => Limit h k (arc t)) p := by
  have hi : AnalyticAt ℝ (fun x : ℝ => (x:ℂ)) p := Complex.ofRealCLM.analyticAt _
  have ha : AnalyticAt ℝ arc p := (hi.sub analyticAt_const).div (hi.add analyticAt_const)
    (plus_ne p)
  have hl := (limit_param h k).analyticOnNhd zone_open _ (arc_zone hp)
  exact (hl.restrictScalars (𝕜 := ℝ)).comp ha

lemma square_analytic {f : ℝ → ℂ} (h : AnalyticAt ℝ f p) :
    AnalyticAt ℝ (fun x => ‖f x‖^2) p := by
  have hr := (Complex.reCLM.analyticAt (f p)).comp h
  have hi := (Complex.imCLM.analyticAt (f p)).comp h
  simp_rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  exact (hr.mul hr).add (hi.mul hi)

lemma analytic_gap : AnalyticOnNhd ℝ gap (Icc (-1:ℝ) 1) := by
  intro p hp
  have ht : |p| ≤ 1 := abs_le.mpr hp
  have he : AnalyticAt ℝ (fun t => Real.exp (2*π*t)) p :=
    (analyticAt_const.mul analyticAt_id).rexp
  exact (square_analytic (limit_analytic ht 1 0)).sub
    (he.mul (square_analytic (limit_analytic ht 0 1)))

lemma nonzero_of_bound {z : ℂ} (h : z.re < -(2/25)) : z ≠ 0 := by
  rintro rfl; norm_num at h

lemma gap_not_zero (h : (ell₁ 1).re < -(2/25)) :
    ¬EqOn gap 0 (Icc (-1:ℝ) 1) := by
  intro hz
  have h₁ := hz (show (1:ℝ) ∈ Icc (-1:ℝ) 1 by norm_num)
  have h₂ := hz (show (-1:ℝ) ∈ Icc (-1:ℝ) 1 by norm_num)
  have hp : |(1:ℝ)| ≤ 1 := by norm_num
  have hu := limit_conj hp 1 0
  have hv := limit_conj hp 0 1
  simp only [map_zero,map_one] at hu hv
  simp only [gap,Pi.zero_apply,hu,hv,RCLike.norm_conj,mul_neg,mul_one,sub_eq_zero] at h₁ h₂
  rw [ell₁_eq hp] at h
  have ht : Real.exp (-(2*π)) < Real.exp (2*π) := by
    rw [Real.exp_lt_exp]; linarith [Real.pi_pos]
  have hn : 0 < ‖Limit 1 0 (arc 1)‖^2 := pow_pos (norm_pos_iff.mpr (nonzero_of_bound h)) _
  have hk : 0 < ‖Limit 0 1 (arc 1)‖^2 := pos_of_mul_pos_right (h₁ ▸ hn) (Real.exp_pos _).le
  exact (mul_lt_mul_of_pos_right ht hk).ne (h₂.symm.trans h₁)

lemma finite_of_bound (h : (ell₁ 1).re < -(2/25)) : exceptional.Finite := by
  have he := (analytic_gap.eqOn_zero_or_eventually_ne_zero_of_preconnected
    isPreconnected_Icc).resolve_left (gap_not_zero h)
  apply (isCompact_Icc.finite_sdiff_of_mem_codiscreteWithin
    (s := {p | gap p ≠ 0}) he).subset
  intro p hp
  obtain ⟨⟨hl,hr⟩,hp⟩ := hp
  have hm : |p| ≤ 1 := by rw [abs_of_pos hl]; exact hr.le
  rw [ell₁_eq hm,ell₂_eq hm] at hp
  exact ⟨⟨by linarith,hr.le⟩,fun hh => hh hp⟩

lemma noncancel (hp : p ∈ Ioo (0:ℝ) 1) (hn : p ∉ exceptional)
    (h k : ℂ) (hh : h ≠ 0) (hk : ‖k/h‖ = Real.exp (π*p)) :
    h*ell₁ p + k*ell₂ p ≠ 0 := by
  intro he
  apply hn
  refine ⟨hp,sub_eq_zero.mpr ?_⟩
  have hu : ell₁ p = -(k/h)*ell₂ p := by
    field_simp
    linear_combination he
  rw [hu,norm_mul,norm_neg,hk,mul_pow,show 2*π*p = π*p+π*p by ring,Real.exp_add,sq]


lemma law_of_bound
    (hh : ∀ p ∈ Icc (0:ℝ) 1, (Limit 1 0 (arc p)).re < -(2/25)) : ArcLaw := by
  have he (p : ℝ) (hp : p ∈ Icc (0:ℝ) 1) : |p| ≤ 1 := by
    rw [abs_of_nonneg hp.1]; exact hp.2
  have hb (p : ℝ) (hp : p ∈ Icc (0:ℝ) 1) : (ell₁ p).re < -(2/25) := by
    rw [ell₁_eq (he p hp)]
    exact hh p hp
  exact ⟨fun p hp => ⟨arc_solutions (he p hp),response_arc (he p hp),hb p hp⟩,
    finite_of_bound (hb 1 ⟨zero_le_one,le_rfl⟩)⟩

end Arc
end DelayedHopf
