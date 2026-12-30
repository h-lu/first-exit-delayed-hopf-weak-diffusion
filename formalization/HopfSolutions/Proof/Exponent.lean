module

public import HopfSolutions.Proof.Scaling

/-! Exact squared modulus of the incident coefficient and its Gaussian limit, including the moving center. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Band
variable {a : Data} {C : ℝ}


/-- Incident coefficient with the common complex growth divided out. -/
def F (a : Data) (η t : ℝ) (j : ℤ) :=
  Complex.exp (-a.lam * t) * incidentCoeff a η (slow a η t) j

def E (a : Data) (x : Site) :=
  a.H ^ 2 * α a x.η ^ 2 / 2 - a.H ^ 2 * y a x + tilt a x ^ 2 - w a x ^ 2

def E₀ (a : Data) (x : Site) :=
  a.H ^ 2 * (a.p * a.M / 2) ^ 2 / 2 - a.H ^ 2 * y a x +
    (a.p * (-2 * y a x) + -(a.p * a.H ^ 2 / 4)) ^ 2 - (-2 * y a x) ^ 2

lemma E_near (ha : a.Valid) (C : ℝ) :
    Near (run a C) (m a) δ (E a) (E₀ a) := by
  have u := ((Near.const (a.H ^ 2)).mul ((α_near ha C).pow 2)).mul (.const (1/2))
  simp_rw [← div_eq_mul_one_div] at u
  exact (((u.sub ((Near.const (a.H ^ 2)).mul (y_slow a C).same)).add
    ((tilt_near ha C).pow 2)).sub ((w_near ha C).pow 2))

lemma real_part (ha : a.Valid) {x : Site} (he : 0 < x.η)
    (hk : k a x.η ^ 2 = 1 - a.p * a.M * x.η) :
    slow a x.η x.t - (zeta a x.η x.j).re = a.M * x.η + x.η ^ 2 * tilt a x := by
  rw [zeta_re, omega_eq ha he hk]
  unfold slow s₀ Data.B Data.c tilt shift hlog
  ring

lemma power_diff (ha : a.Valid) {x : Site} (he : 0 < x.η)
    (hk : k a x.η ^ 2 = 1 - a.p * a.M * x.η) :
    (slow a x.η x.t - (zeta a x.η x.j).re) ^ 2 - omega a x.η x.j ^ 2 =
      a.H ^ 2 * x.η ^ 2 - a.p * a.M * a.H ^ 2 * x.η ^ 3 / 2 +
      (2 * a.M * hlog a x + tilt a x ^ 2 - w a x ^ 2) * x.η ^ 4 := by
  rw [real_part ha he hk, omega_eq ha he hk]
  have hs := ha.M_sq
  unfold Data.c at hs
  have ht : tilt a x = a.p * w a x + (-(a.p * a.H ^ 2 / 4) + x.η * hlog a x) := rfl
  linear_combination x.η ^ 2 * hs + 2 * a.M * x.η ^ 3 * ht

lemma v_exact (ha : a.Valid) {x : Site} (he : 0 < x.η)
    (hk : k a x.η ^ 2 = 1 - a.p * a.M * x.η)
    (hk' : k a x.η = 1 - x.η * α a x.η) :
    1 - v a x = (a.p * a.M * x.η + x.η ^ 2 * α a x.η ^ 2) / 2 - x.η ^ 2 * y a x := by
  rw [v_eq ha he, hk']
  rw [hk'] at hk
  linear_combination -hk / 2

lemma exponent_eq (ha : a.Valid) {x : Site} (he : 0 < x.η)
    (hk : k a x.η ^ 2 = 1 - a.p * a.M * x.η)
    (hk' : k a x.η = 1 - x.η * α a x.η) :
    2 * (phase a x.η x.j (slow a x.η x.t)).re - 2 * a.σ * (x.j : ℝ) =
      15 * L x.η + 2 * a.M * x.t + E a x := by
  have hM := ha.M_pos
  have hh : 2 * a.M * hlog a x = 15 * L x.η + 2 * a.M * x.t := by
    unfold hlog
    field_simp
  have hv := v_exact ha he hk hk'
  unfold v at hv
  rw [phase_re, power_diff ha he hk, hh, eps]
  unfold E
  field_simp
  linear_combination 2 * a.H ^ 2 * hv + 2 * (x.j:ℝ) * x.η ^ 2 * ha.H_sq

lemma E₀_exact (ha : a.Valid) (x : Site) :
    E₀ a x = a.H ^ 4 * (1 + a.p ^ 2) / (16 * a.c) -
      4 * a.c * (y a x + a.H ^ 2 / 8) ^ 2 := by
  have hc := ha.c_pos
  have hm := ha.M_sq
  unfold E₀
  rw [eq_sub_iff_add_eq,eq_div_iff (by positivity)]
  unfold Data.c at *
  linear_combination 2 * a.p ^ 2 * a.H ^ 2 * hm

lemma gaussian_eq (ha : a.Valid) (x : Site) :
    gaussian a x.η x.j =
      2 * π * a.μ ^ 2 * (Real.sqrt a.D) ^ 8 * Real.exp (E₀ a x) := by
  have h := Real.sqrt_pos.mpr ha.D_pos
  have hd : (Real.sqrt a.D) ^ 8 = a.D ^ 4 := by
    rw [show 8 = 2 * 4 by rfl, pow_mul, Real.sq_sqrt ha.D_pos.le]
  have hy : y a x + a.H ^ 2 / 8 =
      Real.sqrt a.D * ((x.j:ℝ) - (k₀ a x.η - a.H ^ 2 / (8 * Real.sqrt a.D))) := by
    unfold y
    field_simp
    ring
  unfold gaussian
  rw [hd, E₀_exact ha, hy,mul_pow (Real.sqrt a.D), Real.sq_sqrt ha.D_pos.le]
  ring_nf

lemma norm_exp_lam (a : Data) (t : ℝ) :
    ‖Complex.exp (-a.lam * t)‖ = Real.exp (-a.M * t) := by
  simp [Complex.norm_exp, Data.lam]

lemma exp_L {η : ℝ} (hη : 0 < η) : Real.exp (15 * L η) = (1 / η) ^ 15 := by
  rw [show (15:ℝ) = (↑(15:ℕ) : ℝ) by norm_num, Real.exp_nat_mul, L,
    Real.exp_log (by positivity)]

lemma F_norm (a : Data) (η t : ℝ) (j : ℤ) :
    ‖F a η t j‖ = Real.exp (-a.M * t) * ‖incidentCoeff a η (slow a η t) j‖ := by
  rw [F, norm_mul, norm_exp_lam]

lemma F_sq (ha : a.Valid) {x : Site} (he : 0 < x.η) (hj : 0 ≤ x.j)
    (hk : k a x.η ^ 2 = 1 - a.p * a.M * x.η)
    (hk' : k a x.η = 1 - x.η * α a x.η) :
    ‖F a x.η x.t x.j‖ ^ 2 =
      2 * π * a.μ ^ 2 * R x ^ 8 * Real.exp (E a x) := by
  have hi : (0 : ℝ) ≤ x.j := by exact_mod_cast hj
  have hn : incidentCoeff a x.η (slow a x.η x.t) x.j =
      (Real.sqrt (2 * π / x.η) * fhat a x.j : ℝ) *
        Complex.exp (phase a x.η x.j (slow a x.η x.t)) := rfl
  have hr : 0 ≤ Real.sqrt (2 * π / x.η) * fhat a x.j :=
    mul_nonneg (Real.sqrt_nonneg _) (ha.fhat_pos _).le
  rw [F_norm, hn, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, Complex.norm_exp,
    fhat, abs_of_nonneg hi]
  have ee := exponent_eq ha he hk hk'
  have htwo (r : ℝ) : Real.exp (2*r) = Real.exp r ^ 2 := by rw [two_mul,Real.exp_add,sq]
  have hex : Real.exp (-a.M * x.t) ^ 2 * Real.exp (-a.σ * (x.j:ℝ)) ^ 2 *
      Real.exp (phase a x.η x.j (slow a x.η x.t)).re ^ 2 =
        (1/x.η) ^ 15 * Real.exp (E a x) := by
    rw [← exp_L he, ← Real.exp_add, ← htwo, ← htwo,
      ← htwo, ← Real.exp_add, ← Real.exp_add]
    congr 1
    linarith
  rw [R, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),div_pow, mul_pow]
  calc
    _ = (2 * π / x.η) * a.μ ^ 2 / (1 + (x.j : ℝ)) ^ 8 *
        (Real.exp (-a.M * x.t) ^ 2 * Real.exp (-a.σ * (x.j:ℝ)) ^ 2 *
          Real.exp (phase a x.η x.j (slow a x.η x.t)).re ^ 2) := by ring
    _ = _ := by rw [hex]; field_simp


end Band
end DelayedHopf
