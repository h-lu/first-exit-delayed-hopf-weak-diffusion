module

public import HopfSolutions.Proof.RootBound

/-! Complex time near the upper cut and the sector on which the principal logarithm splits. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Sector

open Carrier Slit Hyperbolic

variable {a : Data} {d : ℂ} {T x θ : ℝ}

def time (a : Data) (x : ℝ) (d : ℂ) := (x:ℂ) + Complex.I * a.Y - d
def step (a : Data) (d : ℂ) := dslope Complex.exp 0 (-2 * a.M * d)

@[simp] lemma step_zero (a : Data) : step a 0 = 1 := by
  simp [step,dslope_same,Complex.deriv_exp]

lemma step_diff (a : Data) : DifferentiableAt ℂ (step a) 0 := by
  apply AnalyticAt.differentiableAt
  unfold step
  fun_prop

lemma step_eq (a : Data) (d : ℂ) : 1 - Complex.exp (-2 * a.M * d) =
    2 * a.M * d * step a d := by
  have h := sub_smul_dslope Complex.exp 0 (-2*a.M*d)
  rw [Complex.exp_zero,sub_zero,smul_eq_mul] at h
  unfold step
  linear_combination h

lemma diff_eq (ha : a.Valid) (ht : 0 < T) (hx : x = inv a T) (d : ℂ) :
    T - productTime a (time a x d) = ((2 * a.M * T : ℝ):ℂ) * (d * step a d) := by
  have h := (cut_times ha ht hx).1
  have he : productTime a (time a x d) = T * Complex.exp (-2*a.M*d) := by
    rw [time,← h,productTime,productTime,mul_sub,sub_eq_add_neg,Complex.exp_add]
    rw [show -(2*(a.M:ℂ)*d) = -2*a.M*d by ring]
    ring
  rw [he]
  push_cast
  linear_combination (T:ℂ) * step_eq a d

lemma unit_bounds (a : Data) (hθ : 0 < θ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ d in 𝓝 (0:ℂ), step a d ≠ 0 ∧ |(step a d).arg| < θ ∧
      ‖step a d‖ ≤ 2 ∧ ‖Complex.log (step a d)‖ ≤ K * ‖d‖ := by
  have hd := step_diff a
  have h1 : step a 0 ∈ Complex.slitPlane := by rw [step_zero]; exact Complex.one_mem_slitPlane
  obtain ⟨K,hK,hb⟩ := local_bound (g := fun d => Complex.log (step a d)) (hd.clog h1)
    (by simp)
  have ha := ((Complex.continuousAt_arg h1).tendsto.comp hd.continuousAt.tendsto).abs
  have hn := hd.continuousAt.tendsto.norm
  rw [step_zero,Complex.arg_one,abs_zero] at ha
  rw [step_zero,norm_one] at hn
  refine ⟨K,hK,?_⟩
  filter_upwards [hd.continuousAt.eventually_ne (by simp : step a 0 ≠ 0),
    ha.eventually (gt_mem_nhds hθ),hn.eventually (ge_mem_nhds one_lt_two),hb] with d h1 h2 h3 h4
  exact ⟨h1,h2,h3,h4⟩

lemma time_log (ha : a.Valid) (ht : 0 < T) (hx : x = inv a T)
    (hd : d ≠ 0) (hw : step a d ≠ 0)
    (harg : |d.arg| ≤ π - θ) (hu : |(step a d).arg| < θ) :
    productTime a (time a x d) ∈ slit T ∧
      Slit.ell 6 T (productTime a (time a x d)) =
        -Complex.log (6*d) - 2*a.M*x - Complex.log (step a d) := by
  have hs := (abs_add_le d.arg (step a d).arg).trans_lt
    ((add_lt_add_of_le_of_lt harg hu).trans_eq (sub_add_cancel π θ))
  have hp := mul_pos (mul_pos zero_lt_two ha.M_pos) ht
  have he : Complex.log (T - productTime a (time a x d)) =
      ((2*a.M*x:ℝ):ℂ) + (Complex.log d + Complex.log (step a d)) := by
    rw [diff_eq ha ht hx,Complex.log_ofReal_mul hp (mul_ne_zero hd hw),
      Complex.log_mul hd hw ⟨(abs_lt.mp hs).1,(abs_lt.mp hs).2.le⟩]
    rw [hx,inv,mul_div_cancel₀ _ (mul_pos zero_lt_two ha.M_pos).ne']
  constructor
  · have hm : T - productTime a (time a x d) ∈ Complex.slitPlane := by
      apply Complex.mem_slitPlane_iff_arg.mpr
      constructor
      · rw [← Complex.log_im,he,Complex.add_im,Complex.ofReal_im,zero_add,
          Complex.add_im,Complex.log_im,Complex.log_im]
        exact (abs_lt.mp hs).2.ne
      rw [diff_eq ha ht hx]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne') (mul_ne_zero hd hw)
    rw [Complex.mem_slitPlane_iff,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_sub,neg_ne_zero,sub_pos,or_comm] at hm
    exact hm
  rw [Slit.ell,he,show (6:ℂ) = ((6:ℝ):ℂ) by norm_num,Complex.log_ofReal_mul (by norm_num) hd]
  push_cast
  ring

lemma ratio_bound {b b₀ c : ℝ} (ha : a.Valid) (ht : 0 < T) (hx : x = inv a T)
    (hc : 0 < c) (hb : 0 < b₀) (hT : 2 * c * T ≤ 1) (hl : b₀ ≤ b)
    (hs : ‖step a d‖ ≤ 2) :
    ‖arg b T (productTime a (time a x d))‖ ≤ (2*a.M / c / b₀) * ‖d‖ := by
  have hM := ha.M_pos
  have hp := hb.trans_le hl
  rw [arg,diff_eq ha ht hx,norm_div,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg hp.le,Real.norm_of_nonneg (show 0 ≤ 2*a.M*T by positivity)]
  have h : (2*a.M*T)*(‖d‖ * ‖step a d‖) ≤ (2*a.M/c)*‖d‖ := by
    have ht' : 2*a.M*T*2 ≤ 2*a.M/c := by
      rw [le_div_iff₀ hc]
      linarith [mul_le_mul_of_nonneg_left hT hM.le]
    calc
      _ ≤ (2*a.M*T)*(‖d‖ * 2) := by gcongr
      _ = (2*a.M*T*2)*‖d‖ := by ring
      _ ≤ _ := by gcongr
  rw [div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right h hp.le).trans
    (div_le_div_of_nonneg_left (by positivity) hb hl)

lemma clock_bound {u : State} {c : ℝ} (hc : 0 < c) (hu : ∀ i, c ≤ ‖u i‖^2)
    (ht : T = blowup (‖u .plus‖^2) (‖u .minus‖^2)) : 2*c*T ≤ 1 := by
  subst T
  have hs := add_pos (hc.trans_le (hu .plus)) (hc.trans_le (hu .minus))
  have h := Clock.bounds (sq_nonneg _) (sq_nonneg _) hs
  exact (mul_le_mul_of_nonneg_right
    (show 2*c ≤ ‖u .plus‖^2 + ‖u .minus‖^2 by linarith [hu .plus,hu .minus])
    (Clock.positive (sq_nonneg _) (sq_nonneg _) hs).le).trans (by linarith [h.2])

end Sector
end DelayedHopf
