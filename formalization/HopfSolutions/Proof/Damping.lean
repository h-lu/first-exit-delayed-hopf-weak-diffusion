module

public import HopfSolutions.Proof.Exponent

/-! Uniform negative quadratic bounds for the exact and limiting exponents, with no frequency cutoff. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Band
variable {a : Data} {C : ℝ}


def rate (a : Data) := a.c * a.D / 32
lemma rate_pos (ha : a.Valid) : 0 < rate a := div_pos (mul_pos ha.c_pos ha.D_pos) (by norm_num)

lemma y_bound (ha : a.Valid) (x : Site) :
    a.D * (m a x) ^ 2 ≤ 2 * (y a x) ^ 2 + 2 * a.D := by
  have ho : |(N a x.η : ℝ) - k₀ a x.η| ≤ 1 := odd_distance _
  have h1 : ((N a x.η : ℝ) - k₀ a x.η) ^ 2 ≤ 1 := by
    nlinarith [sq_abs ((N a x.η : ℝ) - k₀ a x.η), abs_nonneg ((N a x.η : ℝ) - k₀ a x.η)]
  have h2 : (m a x) ^ 2 ≤ 2 * ((x.j : ℝ) - k₀ a x.η) ^ 2 + 2 := by
    unfold m
    linarith [sq_nonneg ((x.j:ℝ) - k₀ a x.η + ((N a x.η:ℝ) - k₀ a x.η))]
  unfold y
  rw [mul_pow, Real.sq_sqrt ha.D_pos.le]
  linarith [mul_le_mul_of_nonneg_left h2 ha.D_pos.le]

def bound (a : Data) (A : ℝ) := a.H ^ 2 * (a.p * a.M) ^ 2 / 2 +
  (1 + 2 * a.p ^ 2 / a.c) * A ^ 2 + 4 * a.H ^ 4 / a.c + a.c * a.D / 16

lemma tilt_bound (ha : a.Valid) (u b : ℝ) :
    (a.p * u + b)^2 - u^2 ≤ -(a.c / 2) * u^2 + (1 + 2*a.p^2 / a.c) * b^2 := by
  have hc := ha.c_pos
  have hc' : a.c = 1 - a.p^2 := rfl
  have h : a.c/2 * u^2 - 2*a.p*u*b + 2*a.p^2/a.c*b^2 ≥ 0 := by
    apply nonneg_of_mul_nonneg_left _ hc
    rw [add_mul, mul_right_comm (2*a.p^2/a.c), div_mul_cancel₀ _ hc.ne']
    linarith [sq_nonneg (a.c*u-2*a.p*b)]
  rw [hc'] at *
  linarith

lemma reduce_exp (ha : a.Valid) {x : Site} {u b A z : ℝ}
    (hz : z ^ 2 ≤ (a.p * a.M) ^ 2) (hb : b^2 ≤ A^2) (hu : y a x ^ 2 / 4 ≤ u ^ 2) :
    a.H ^ 2 * z ^ 2 / 2 - a.H ^ 2 * y a x + (a.p*u + b) ^ 2 - u ^ 2 ≤
    bound a A - rate a * (m a x)^2 := by
  have hc := ha.c_pos
  have h : -(a.H ^ 2) * y a x ≤ a.c * y a x ^ 2 / 16 + 4 * a.H ^ 4 / a.c := by
    apply le_of_mul_le_mul_right _ hc
    rw [add_mul, div_mul_cancel₀ _ hc.ne']
    linarith [sq_nonneg (a.c * y a x + 8 * a.H^2)]
  unfold bound rate
  linarith only [h,tilt_bound ha u b,mul_le_mul_of_nonneg_left hz (sq_nonneg a.H),
    mul_le_mul_of_nonneg_left hb (show 0 ≤ 1 + 2*a.p^2/a.c by positivity),
    mul_le_mul_of_nonneg_left hu hc.le,mul_le_mul_of_nonneg_left (y_bound ha x) hc.le]

lemma exponents_le (ha : a.Valid) (C : ℝ) :
    ∃ B : ℝ, ∀ᶠ x in run a C,
      E a x ≤ B - rate a * (m a x)^2 ∧ E₀ a x ≤ B - rate a * (m a x)^2 := by
  let d := -(a.p * a.H ^ 2 / 4)
  let A := |d| + timeK a C
  have ht := timeK_pos ha C
  have hA : |d| ≤ A := le_add_of_nonneg_right ht.le
  refine ⟨bound a A,?_⟩
  filter_upwards [(at_scale a C).eventually (k_small ha), in_range a C, δ_small a C,
    hlog_le ha C] with x hk hj he hl
  have hi : (0:ℝ) ≤ x.j := by exact_mod_cast hj.2
  have hv : 0 ≤ v a x := by unfold v; positivity
  have hη := he.1
  have hs : |shift a x| ≤ A := by
    apply (abs_add_le d (x.η * hlog a x)).trans
    rw [abs_of_nonneg (mul_nonneg he.1.le hl.1)]
    apply add_le_add_right
    have hh := mul_le_mul_of_nonneg_left hl.2 hη.le
    have hh' := mul_le_mul_of_nonneg_right he.2.2 ht.le
    unfold δ at hh'
    linarith
  constructor
  · apply reduce_exp ha (pow_le_pow_left₀ hk.2.2.2.2.1 hk.2.2.2.2.2 2)
      ((sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hs 2))
    unfold w
    rw [mul_pow, neg_sq]
    have hu : 1 / 4 ≤ (v a x + k a x.η) ^ 2 := by nlinarith [hk.1]
    linarith [mul_le_mul_of_nonneg_right hu (sq_nonneg (y a x))]
  · have hp := mul_pos ha.p_pos ha.M_pos
    exact reduce_exp ha (pow_le_pow_left₀ (half_pos hp).le (half_le_self hp.le) 2)
      ((sq_abs d).symm.trans_le (pow_le_pow_left₀ (abs_nonneg d) hA 2))
      (by nlinarith [sq_nonneg (y a x)] : y a x ^ 2 / 4 ≤ (-2 * y a x) ^ 2)

lemma exp_diff {x y z : ℝ} (hx : Real.exp x ≤ z) (hy : Real.exp y ≤ z) :
    |Real.exp x - Real.exp y| ≤ z * |x-y| := by
  have aux (u v : ℝ) (h : Real.exp u ≤ z) :
      Real.exp u - Real.exp v ≤ z * |u-v| := by
    have h₀ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (v-u)) (Real.exp_pos u).le
    rw [← Real.exp_add,sub_add_cancel] at h₀
    calc
      _ ≤ Real.exp u * (u-v) := by linarith
      _ ≤ Real.exp u * |u-v| := mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_right h (abs_nonneg _)
  exact abs_sub_le_iff.mpr ⟨aux x y hx, by rw [abs_sub_comm]; exact aux y x hy⟩

lemma exp_bounds (ha : a.Valid) (C : ℝ) :
    ∃ K > (0 : ℝ), ∀ᶠ x in run a C,
      Real.exp (E a x) ≤ K * weight (m a) (-rate a) x ∧
      |Real.exp (E a x) - Real.exp (E₀ a x)| ≤
        K * weight (m a) (-rate a) x * |E a x - E₀ a x| := by
  obtain ⟨B,hB⟩ := exponents_le ha C
  refine ⟨Real.exp B,Real.exp_pos _,?_⟩
  filter_upwards [hB] with x hx
  have hw : Real.exp B * weight (m a) (-rate a) x =
      Real.exp (B - rate a * (m a x)^2) := by
    rw [weight, ← Real.exp_add, neg_mul, ← sub_eq_add_neg]
  rw [hw]
  exact ⟨Real.exp_le_exp.mpr hx.1, exp_diff (Real.exp_le_exp.mpr hx.1)
    (Real.exp_le_exp.mpr hx.2)⟩

end Band
end DelayedHopf
