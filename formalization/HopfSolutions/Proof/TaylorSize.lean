module

public import HopfSolutions.Proof.TaylorParameter

/-! Cauchy estimates for the projected polynomial, its variation and the two spatial derivatives. -/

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


lemma Disk.nn (hf : Disk R C f) (hR : 0 < R) : 0 ≤ C :=
  (norm_nonneg _).trans (hf.real_le (x := 0) (by simpa using hR.le))

lemma series_bound {P : ℕ → ℂ} (hr : r ∈ Icc 0 (R/2)) (hR : 0 < R)
    (hC : 0 ≤ C) (h : ∀ d, ‖P d‖ ≤ C/R^d) (m : ℕ) :
    pnorm m r P ≤ 2*C := by
  have hv := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).summable.sum_le_tsum (Finset.range (m+1)) (fun _ _ => by positivity)
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hv
  apply le_trans (b := C * ∑ d ∈ Finset.range (m+1), (1/2:ℝ)^d)
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun d _ =>
      (mul_le_mul_of_nonneg_right (h d) (pow_nonneg hr.1 d)).trans (by
        rw [div_mul_eq_mul_div, mul_div_assoc,← div_pow]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (div_nonneg hr.1 hR.le) ((div_le_iff₀ hR).mpr (by linarith [hr.2])) d)
          hC)
  linarith only [mul_le_mul_of_nonneg_left hv hC]

lemma Disk.poly (hf : Disk R C f) (hR : 0 < R) (hr : r ∈ Icc 0 (R/2)) (m : ℕ) :
    pnorm m r (coef f) ≤ 2*C := series_bound hr hR (hf.nn hR) (hf.bound hR) m

def flat (z : ℂ) (d : ℕ) := if d = 0 then z else 0

lemma vanish_bound {P : ℕ → ℂ} (hr : r ∈ Icc 0 (R/2)) (hR : 0 < R)
    (h₀ : P 0 = 0) (m : ℕ) :
    pnorm m r P ≤ (2*r/R)*pnorm m (R/2) P := by
  let q := 2*r/R
  have hq : q ∈ Icc 0 1 :=
    ⟨div_nonneg (mul_nonneg zero_le_two hr.1) hR.le,(div_le_one hR).mpr (by linarith [hr.2])⟩
  rw [pnorm,pnorm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d _
  cases d with
  | zero => simp [h₀]
  | succ d =>
    have h : r = q * (R/2) := by unfold q; field_simp
    conv_lhs => rw [h,mul_pow]
    rw [mul_left_comm,← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_of_le_one hq.1 hq.2 (Nat.succ_ne_zero d)) (norm_nonneg (P (d+1)))) (pow_nonneg (half_pos hR).le (d+1))

lemma Disk.variation (hf : Disk R C f) (hR : 0 < R)
    (hr : r ∈ Icc 0 (R/2)) (m : ℕ) :
    pnorm m r (coef f-flat (f 0)) ≤ (2*r/R)*(2*C) := by
  apply (vanish_bound hr hR (by simp [flat]) m).trans
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (mul_nonneg zero_le_two hr.1) hR.le)
  apply le_trans _ (hf.poly hR ⟨(half_pos hR).le,le_rfl⟩ m)
  apply pnorm_le (half_pos hR).le
  intro d _
  cases d <;> simp [flat]

lemma gradient_coef (f : ℝ → ℂ) : gradient (coef f) = coef (deriv f) := by
  funext d
  rw [gradient,coef,coef,iteratedDeriv_succ',Nat.factorial_succ,Nat.cast_mul]
  have h : ((d+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  rw [Nat.cast_add,Nat.cast_one] at h ⊢
  field_simp

end Taylor
end DelayedHopf
