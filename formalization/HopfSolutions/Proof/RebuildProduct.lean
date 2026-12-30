module

public import HopfSolutions.Proof.RebuildEntrance

/-! Exact binary Taylor projection and a quantitative estimate for its omitted powers. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Rebuild

open Growth Tracks Passage Spectral Wiener Cells

variable {a : Data} {b : Setup} {η χ r R Z x y t s A B C D K : ℝ}
variable {m d k : ℕ} {i : Channel} {n j : ℤ} {X : Space} {P Q : ℕ → ℂ}
variable {p q : ℤ → ℂ} {u v : Jet} {J W : ℂ → Jet} {z w : ℂ}
variable {N₀ : ℤ} {F G H : ℕ → ℤ → ℂ}

def times (P Q : ℕ → ℂ) (d : ℕ) :=
  ∑ j ∈ Finset.range (d+1), P j * Q (d-j)

lemma projected (P Q : ℕ → ℂ) (m : ℕ) (Z : ℝ) :
    eval m Z (times P Q) =
      ∑ j ∈ Finset.range (m+1), ∑ k ∈ Finset.range (m+1-j),
        P j*(Z:ℂ)^j*(Q k*(Z:ℂ)^k) := by
  rw [← Finset.sum_range_diag_flip (m+1) (fun j k => P j*(Z:ℂ)^j*(Q k*(Z:ℂ)^k))]
  unfold eval times
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have he : (Z:ℂ)^j * (Z:ℂ)^(d-j) = (Z:ℂ)^d := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  rw [mul_mul_mul_comm (P j),he]

lemma remainder (P Q : ℕ → ℂ) (m : ℕ) (Z : ℝ) :
    eval m Z P * eval m Z Q - eval m Z (times P Q) =
      ∑ j ∈ Finset.range (m+1), ∑ k ∈ Finset.Ico (m+1-j) (m+1),
        P j*(Z:ℂ)^j*(Q k*(Z:ℂ)^k) := by
  rw [projected,eval,eval,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  exact sub_eq_of_eq_add' (Finset.sum_range_add_sum_Ico _ (Nat.sub_le _ j)).symm

lemma power_piece (hr : 0 ≤ r) (hz : |Z| ≤ r/2) (P Q : ℕ → ℂ) {j k : ℕ} (hm : m ≤ j+k) :
    ‖P j*(Z:ℂ)^j*(Q k*(Z:ℂ)^k)‖ ≤ ‖P j‖*r^j * (‖Q k‖*r^k) * (1/2)^m := by
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  apply (mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg Z) hz j) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg Z) hz k) (norm_nonneg _))
    (by positivity) (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hm) (by positivity))
  rw [div_eq_mul_one_div r,mul_pow,mul_pow,pow_add]
  exact le_of_eq (by ring)

lemma eval_times (hz : |Z| ≤ r/2) (P Q : ℕ → ℂ) (m : ℕ) :
    ‖eval m Z (times P Q) - eval m Z P * eval m Z Q‖ ≤
      pnorm m r P * pnorm m r Q * (1/2)^m := by
  have hr : 0 ≤ r := by linarith [abs_nonneg Z]
  rw [norm_sub_rev,remainder]
  apply (norm_sum_le ..).trans
  unfold pnorm
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [Finset.mul_sum,Finset.sum_mul]
  apply (norm_sum_le ..).trans
  apply le_trans (Finset.sum_le_sum (fun k hk => power_piece hr hz P Q (j := j) (k := k)
    (m := m) (by have := Finset.mem_Ico.mp hk; omega)))
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hk => Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2) (fun _ _ _ => by positivity)

end Rebuild
end DelayedHopf
