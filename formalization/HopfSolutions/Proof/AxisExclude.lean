module

public import HopfSolutions.Proof.AxisSpeed
public import HopfSolutions.Proof.TimeExtend

/-! At an extremum of the first intensity only quadratic loss is possible. A simple zero of the other intensity then excludes a maximum of the speed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Theta

variable {f g : ℂ → ℂ} {x : ℝ}

lemma second_term (hf : Differentiable ℂ f) (hmax : ∀ y : ℝ, ‖f y‖^2 ≤ ‖f x‖^2) :
    ∃ r : ℝ → ℝ, ContinuousAt r x ∧ ∀ y : ℝ, ‖f y‖^2 - ‖f x‖^2 = (y-x)^2 * r y := by
  let F := power f
  have hF : Differentiable ℂ F := power_diff hf
  have hm : IsLocalMax (fun y : ℝ => (F y).re) x := by
    refine Eventually.of_forall (fun y => ?_)
    simpa only [F,power_real,Complex.ofReal_re] using hmax y
  have hd := hm.hasDerivAt_eq_zero (hF x).hasDerivAt.real_of_complex
  let G := dslope F (x:ℂ)
  have hG := (hF.analyticAt (x:ℂ)).dslope (x:ℂ)
  refine ⟨fun y => (dslope G (x:ℂ) y).re,?_,?_⟩
  · exact Complex.continuous_re.continuousAt.comp
      ((hG.dslope (x:ℂ)).continuousAt.comp Complex.continuous_ofReal.continuousAt)
  intro y
  have h1 := congrArg Complex.re (sub_smul_dslope F (x:ℂ) (y:ℂ))
  have h2 := congrArg Complex.re (sub_smul_dslope G (x:ℂ) (y:ℂ))
  simp only [smul_eq_mul,Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
    Complex.ofReal_im,sub_zero,zero_mul] at h1 h2
  have h0 : (G x).re = 0 := by unfold G; rw [dslope_same]; exact hd
  rw [h0,sub_zero] at h2
  change (y-x)*(G y).re = (power f y).re - (power f x).re at h1
  rw [power_real,power_real,Complex.ofReal_re,Complex.ofReal_re] at h1
  rw [← h1,← h2,sq,mul_assoc]

lemma simple_term (hg : Differentiable ℂ g) (hz : g x = 0) (hd : deriv g x ≠ 0) :
    ∃ s : ℝ → ℝ, ContinuousAt s x ∧ 0 < s x ∧
      ∀ y : ℝ, ‖g y‖^2 = (y-x)^2 * s y := by
  refine ⟨fun y => ‖dslope g (x:ℂ) y‖^2,?_,?_,?_⟩
  · exact (((hg.analyticAt (x:ℂ)).dslope (x:ℂ)).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).norm.pow 2
  · dsimp only; rw [dslope_same]; exact pow_pos (norm_pos_iff.mpr hd) _
  intro y
  have he := sub_smul_dslope g (x:ℂ) (y:ℂ)
  rw [smul_eq_mul,hz,sub_zero] at he
  rw [← he,norm_mul,mul_pow,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]

lemma no_axis (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hp : 0 < ‖f x‖^2) (hz : g x = 0) (hd : deriv g x ≠ 0)
    (hm : ∀ y : ℝ, Clock.speed (‖f y‖^2) (‖g y‖^2) ≤ Clock.speed (‖f x‖^2) (‖g x‖^2)) :
    False := by
  have he : ‖g x‖^2 = 0 := by simp [hz]
  simp only [he,axis hp] at hm
  have hmax (y : ℝ) : ‖f y‖^2 ≤ ‖f x‖^2 := by
    have h := (Clock.speed_bounds (sq_nonneg _) (sq_nonneg _)).1.trans (hm y)
    linarith [sq_nonneg ‖g y‖]
  obtain ⟨r,hr,hr'⟩ := second_term hf hmax
  obtain ⟨s,hs,hp',hs'⟩ := simple_term hg hz hd
  let K := (2*|r x| + 1)/s x
  have hK : 0 < K := by unfold K; positivity
  have h0 : 0 < 2*r x + K*s x := by
    unfold K
    rw [div_mul_cancel₀ _ hp'.ne']
    linarith [neg_le_abs (r x)]
  have ha := ((hr.const_mul 2).add (hs.const_mul K)).tendsto.eventually_const_lt h0
  have hb := gain_near (P := fun y : ℝ => ‖f y‖^2) (Q := fun y : ℝ => ‖g y‖^2)
    ((hf.continuous.comp Complex.continuous_ofReal).norm.pow 2).continuousAt
    ((hg.continuous.comp Complex.continuous_ofReal).norm.pow 2).continuousAt hp he (fun _ => sq_nonneg _) hK
  obtain ⟨y,hy,h₁,h₂⟩ := ((eventually_mem_nhdsWithin (s := {x}ᶜ) (a := x)).and
    ((ha.and hb).filter_mono nhdsWithin_le_nhds)).exists
  have ht := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (show y ≠ x from hy))) h₁
  have hle := h₂.trans (hm y)
  rw [hs' y] at hle
  dsimp only [Pi.add_apply] at ht
  linarith [hr' y]

end Theta
end DelayedHopf
