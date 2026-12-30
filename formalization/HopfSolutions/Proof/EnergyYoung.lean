module

public import HopfSolutions.Proof.EnergyPoint

/-! Absorbing the weighted flux terms in both the field and gradient identities. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace DampingEnergy

open Heat


def production (l : ℂ) (γ q : ℝ) (u y z r : ℂ) :=
  dot u r - dot y (l*y) - q*dot u (l*y) +
    γ*(-dot z (l*z+r) - q*dot y (l*z+r))

lemma young {R : ℝ} (hR : 0 < R) (x y : ℝ) :
    x*y ≤ R/2*y^2 + x^2/R := by
  field_simp
  nlinarith [sq_nonneg (R*y-x),sq_nonneg x]

lemma minus_dot (u v : ℂ) {q : ℝ} (hq : |q| ≤ 1) :
    -(q*dot u v) ≤ ‖u‖ * ‖v‖ := by
  refine (neg_le_abs _).trans ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hq).trans (abs_real_inner_le_norm u v)

variable {a : Data}

lemma base_flux (ha : a.Valid) {q : ℝ} (hq : |q| ≤ 1) (u y : ℂ) :
    -dot y (diffusion a*y) - q*dot u (diffusion a*y) ≤
      (‖diffusion a‖^2/a.R)*‖u‖^2 - a.R/2*‖y‖^2 := by
  have h := minus_dot u (diffusion a*y) hq
  rw [norm_mul] at h
  have hy := young ha.R_pos (‖diffusion a‖*‖u‖) ‖y‖
  rw [mul_pow,← div_mul_eq_mul_div] at hy
  rw [dot,dot_mul,diffusion_re]
  unfold dot at h ⊢
  linarith

lemma grad_flux (ha : a.Valid) {q : ℝ} (hq : |q| ≤ 1) (y z r : ℂ) :
    -dot z (diffusion a*z+r) - q*dot y (diffusion a*z+r) ≤
      (1/a.R+1)*‖r‖^2 + (‖diffusion a‖^2/a.R+1)*‖y‖^2 := by
  have hy := minus_dot y (diffusion a*z+r) hq
  have hb := (norm_add_le (diffusion a*z) r)
  rw [norm_mul] at hb
  have hy' := hy.trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
  have hz := (neg_le_abs (dot z r)).trans (abs_real_inner_le_norm z r)
  have hz' := young ha.R_pos ‖r‖ ‖z‖
  have h := young ha.R_pos (‖diffusion a‖*‖y‖) ‖z‖
  rw [mul_pow,← div_mul_eq_mul_div] at h
  rw [dot,inner_add_right,dot_mul,diffusion_re]
  rw [add_mul (1/a.R),div_mul_eq_mul_div,one_mul]
  unfold dot at hy' hz ⊢
  linarith [sq_nonneg (‖y‖-‖r‖),sq_nonneg ‖r‖,sq_nonneg ‖y‖]

def coarse (a : Data) (A : ℝ) :=
  A + ‖diffusion a‖^2/a.R + (1/a.R+1)*A + 1

lemma coarse_bounds (ha : a.Valid) {A : ℝ} (hA : 1 ≤ A) :
    1 ≤ coarse a A ∧ A + ‖diffusion a‖^2/a.R ≤ coarse a A ∧
    (1/a.R+1)*A ≤ coarse a A ∧ ‖diffusion a‖^2/a.R+1 ≤ coarse a A := by
  have hr := ha.R_pos
  have hp := zero_lt_one.trans_le hA
  have hu : 0 ≤ ‖diffusion a‖^2/a.R := by positivity
  have hv : 0 ≤ (1/a.R+1)*A := by positivity
  unfold coarse
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

lemma coarse_estimate (ha : a.Valid) {A γ q : ℝ} {u y z r : ℂ}
    (hA : 1 ≤ A) (hγ : 0 ≤ γ) (hq : |q| ≤ 1)
    (hu : dot u r ≤ A*(1+‖u‖^2) - ‖u‖^4)
    (hr : ‖r‖^2 ≤ A*(1+‖u‖^2+‖u‖^6)) :
    production (diffusion a) γ q u y z r ≤
      coarse a A * (1+‖u‖^2) - ‖u‖^4 - a.R/2*‖y‖^2 +
        γ * (coarse a A * (1+‖u‖^2+‖u‖^6+‖y‖^2)) := by
  obtain ⟨_,h1,h2,h3⟩ := coarse_bounds ha hA
  have ht := ha.R_pos
  have hy := base_flux ha hq u y
  unfold production
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left ((grad_flux ha hq y z r).trans ?_) hγ)
  · have hb := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1+‖u‖^2 by positivity)
    linarith [show 0 ≤ ‖diffusion a‖^2/a.R by positivity]
  rw [mul_add (coarse a A)]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right h3 (sq_nonneg _))
  refine (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 1/a.R+1)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h2 (by positivity)

end DampingEnergy
end DelayedHopf
