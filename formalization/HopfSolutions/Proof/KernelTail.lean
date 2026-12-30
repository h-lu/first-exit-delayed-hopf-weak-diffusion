module

public import HopfSolutions.Proof.Gaussian
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Two estimates for a monotone tail of the complex swept Gaussian. The second uses oscillation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf


variable {a : Data} {η s l r : ℝ} {j : ℤ}

def IsTail (A s l r : ℝ) : Prop :=
  (r ≤ A ∧ (s - A)^2 ≤ (r - A)^2) ∨
  (A ≤ l ∧ (s - A)^2 ≤ (l - A)^2)

lemma kernel_cont (a : Data) (η : ℝ) (j : ℤ) (s : ℝ) : Continuous (kernel a η j s) :=
  continuous_iff_continuousAt.mpr fun _ => (kernel_right _ _ _ _ _).continuousAt

lemma kernel_tail_unit (hη : 0 < η) (h : IsTail (zeta a η j).re s l r) {x : ℝ}
    (hx : x ∈ Icc l r) : ‖kernel a η j s x‖ ≤ 1 := by
  rw [kernel_norm, Real.exp_le_one_iff]
  refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ?_) (by have := eps_pos hη; positivity)
  rcases h with ⟨hr,hr'⟩ | ⟨hl,hl'⟩
  · apply hr'.trans
    rw [← neg_sq, ← neg_sq (x - _)]
    exact pow_le_pow_left₀ (by linarith) (by linarith [hx.2]) _
  · exact hl'.trans (pow_le_pow_left₀ (by linarith) (by linarith [hx.1]) _)

private lemma major {u v y e : ℝ} (h : u + y ^ 2 ≤ v) (he : 0 < e) (he' : e ≤ 1) :
    (u - v) / (2 * e) ≤ 1 - y := by
  have h1 : (u - v) / (2 * e) ≤ -(y ^ 2 / 2) := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * e)).mpr
    nlinarith [mul_le_mul_of_nonneg_right he' (sq_nonneg y)]
  exact h1.trans (by nlinarith [sq_nonneg (y-1)])

lemma kernel_tail_crude (hη : 0 < η) (h1 : η ≤ 1) (hlr : l ≤ r)
    (h : IsTail (zeta a η j).re s l r) :
    ‖∫ x in l..r, kernel a η j s x‖ ≤ Real.exp 1 := by
  have hε : eps η ≤ 1 := pow_le_one₀ hη.le h1
  rcases h with ⟨hr,hs⟩ | ⟨hl,hs⟩
  · let f : ℝ → ℝ := fun x => Real.exp (x + (1 - r))
    have hp (x : ℝ) (hx : x ∈ Ioc l r) : ‖kernel a η j s x‖ ≤ f x := by
      dsimp [f]
      rw [kernel_norm, Real.exp_le_exp, show x + (1-r) = 1-(r-x) by ring]
      apply major _ (eps_pos hη) hε
      nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hr)]
    refine (intervalIntegral.norm_integral_le_of_norm_le hlr (Eventually.of_forall hp)
      ((show Continuous f by unfold f; fun_prop).intervalIntegrable _ _)).trans ?_
    dsimp [f]
    rw [intervalIntegral.integral_comp_add_right Real.exp, integral_exp, show r + (1-r) = 1 by ring]
    exact sub_le_self _ (Real.exp_pos _).le
  · let f : ℝ → ℝ := fun x => Real.exp (1 + l - x)
    have hp (x : ℝ) (hx : x ∈ Ioc l r) : ‖kernel a η j s x‖ ≤ f x := by
      dsimp [f]
      rw [kernel_norm, Real.exp_le_exp, show 1 + l - x = 1-(x-l) by ring]
      apply major _ (eps_pos hη) hε
      nlinarith [mul_nonneg (sub_nonneg.mpr hx.1.le) (sub_nonneg.mpr hl)]
    refine (intervalIntegral.norm_integral_le_of_norm_le hlr (Eventually.of_forall hp)
      ((show Continuous f by unfold f; fun_prop).intervalIntegrable _ _)).trans ?_
    dsimp [f]
    rw [intervalIntegral.integral_comp_sub_left Real.exp, integral_exp, add_sub_cancel_right]
    exact sub_le_self _ (Real.exp_pos _).le

lemma kernel_weighted_deriv (hη : 0 < η) (a : Data) (s : ℝ) (j : ℤ) (x : ℝ) :
    HasDerivAt (fun y => eps η * ‖kernel a η j s y‖)
      (((zeta a η j).re - x) * ‖kernel a η j s x‖) x := by
  let A := (zeta a η j).re
  have he := eps_pos hη
  simp_rw [kernel_norm]
  convert ((((((hasDerivAt_id' x).sub_const A).pow 2).const_sub ((s - A)^2)).div_const
    (2 * eps η)).exp.const_mul (eps η)) using 1
  simp only [A, Pi.pow_apply]
  field_simp
  ring

lemma kernel_weighted (hη : 0 < η) (hlr : l ≤ r)
    (h : IsTail (zeta a η j).re s l r) :
    ‖∫ x in l..r, ((x : ℂ) - (zeta a η j).re) * kernel a η j s x‖ ≤ eps η := by
  let A := (zeta a η j).re
  let K := kernel a η j s
  let w (x : ℝ) := ((x : ℂ) - A) * K x
  let d (x : ℝ) := (A - x) * ‖K x‖
  have hc : Continuous K := kernel_cont _ _ _ _
  have hd : Continuous d := (continuous_const.sub continuous_id').mul hc.norm
  have heq : (∫ x in l..r, d x) = eps η * ‖K r‖ - eps η * ‖K l‖ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => kernel_weighted_deriv hη a s j x) (hd.intervalIntegrable _ _)
  have hb : ∀ x ∈ Icc l r, eps η * ‖K x‖ ≤ eps η := fun x hx =>
    mul_le_of_le_one_right (eps_pos hη).le (kernel_tail_unit hη h hx)
  have ht : ∀ x, 0 ≤ eps η * ‖K x‖ := fun x => mul_nonneg (eps_pos hη).le (norm_nonneg _)
  apply (intervalIntegral.norm_integral_le_integral_norm hlr).trans
  change (∫ x in l..r, ‖w x‖) ≤ _
  rcases h with ⟨hr,_⟩ | ⟨hl,_⟩
  · have hh : EqOn (fun x => ‖w x‖) d (uIcc l r) := by
      rw [uIcc_of_le hlr]
      intro x hx
      dsimp only [w, d]
      rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr (hx.2.trans hr)), neg_sub]
    rw [intervalIntegral.integral_congr hh, heq]
    exact (sub_le_self _ (ht _)).trans (hb r ⟨hlr,le_rfl⟩)
  · have hh : EqOn (fun x => ‖w x‖) (fun x => -d x) (uIcc l r) := by
      rw [uIcc_of_le hlr]
      intro x hx
      dsimp only [w, d]
      rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (hl.trans hx.1)), ← neg_mul, neg_sub]
    rw [intervalIntegral.integral_congr hh, intervalIntegral.integral_neg, heq, neg_sub]
    exact (sub_le_self _ (ht _)).trans (hb l ⟨le_rfl,hlr⟩)


lemma kernel_offset_integral (hη : 0 < η) (a : Data) (s : ℝ) (j : ℤ) (l r : ℝ) :
    (Complex.I * omega a η j) * (∫ x in l..r, kernel a η j s x) =
      eps η * (kernel a η j s r - kernel a η j s l) +
        ∫ x in l..r, ((x : ℂ) - (zeta a η j).re) * kernel a η j s x := by
  let K := kernel a η j s
  let w (x : ℝ) := ((x : ℂ) - (zeta a η j).re) * K x
  let y (x : ℝ) := (Complex.I * omega a η j) * K x
  have hc : Continuous K := kernel_cont _ _ _ _
  have hw : Continuous w := by unfold w; fun_prop
  have hy : Continuous y := continuous_const.mul hc
  have hd (x : ℝ) : HasDerivAt (fun t => (eps η : ℂ) * K t) (y x - w x) x := by
    have he := Complex.ofReal_ne_zero.mpr (eps_pos hη).ne'
    convert (kernel_right a η j s x).const_mul (eps η : ℂ) using 1
    dsimp only [y, w, K]
    field_simp
    rw [zeta_re, zeta]
    push_cast
    ring
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := l) (b := r)
    (fun x _ => hd x) ((hy.sub hw).intervalIntegrable _ _)
  change (∫ x in l..r, y x - w x) = _ at H
  rw [intervalIntegral.integral_sub (hy.intervalIntegrable _ _) (hw.intervalIntegrable _ _)] at H
  rw [← intervalIntegral.integral_const_mul, mul_sub]
  exact sub_eq_iff_eq_add.mp H

/-- Nonstationary tails. The signed frequency appears as an absolute value
after integrating the complex derivative, not before it. -/
lemma kernel_tail_osc (hη : 0 < η) (hlr : l ≤ r) (h : IsTail (zeta a η j).re s l r) :
    |omega a η j| * ‖∫ x in l..r, kernel a η j s x‖ ≤ 3 * eps η := by
  have h1 := kernel_tail_unit hη h (left_mem_Icc.mpr hlr)
  have h2 := kernel_tail_unit hη h (right_mem_Icc.mpr hlr)
  have h3 := kernel_weighted hη hlr h
  have h4 : ‖kernel a η j s r - kernel a η j s l‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith)
  have W : ‖Complex.I * omega a η j‖ = |omega a η j| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [← W, ← norm_mul, kernel_offset_integral hη]
  apply (norm_add_le _ _).trans
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (eps_pos hη).le]
  linarith [mul_le_mul_of_nonneg_left h4 (eps_pos hη).le]

def tailWeight (a : Data) (j : ℤ) := 3 + a.D * Real.exp 1 * (j : ℝ) ^ 2

/-- Combine the two bounds using 1 = ωⱼ + D ε j². No clipping parameter
and no lower bound on a potentially vanishing ωⱼ are required. -/
lemma kernel_tail (ha : a.Valid) (hη : 0 < η) (h1 : η ≤ 1) (hlr : l ≤ r)
    (h : IsTail (zeta a η j).re s l r) :
    ‖∫ x in l..r, kernel a η j s x‖ ≤ tailWeight a j * eps η := by
  let Q := ‖∫ x in l..r, kernel a η j s x‖
  have hQ : 0 ≤ Q := norm_nonneg _
  have he := kernel_tail_crude hη h1 hlr h
  have hw : omega a η j * Q ≤ 3 * eps η :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) hQ).trans (kernel_tail_osc hη hlr h)
  have hR : 0 ≤ a.D * eps η * (j : ℝ) ^ 2 :=
    mul_nonneg (mul_nonneg ha.D_pos.le (eps_pos hη).le) (sq_nonneg _)
  have h3 : a.D * eps η * (j : ℝ) ^ 2 * Q ≤ _ := mul_le_mul_of_nonneg_left he hR
  unfold omega at hw
  change Q ≤ _
  unfold tailWeight
  linarith

lemma tailWeight_pos (ha : a.Valid) (j : ℤ) : 0 < tailWeight a j := by
  unfold tailWeight
  have := ha.D_pos
  positivity


end DelayedHopf
