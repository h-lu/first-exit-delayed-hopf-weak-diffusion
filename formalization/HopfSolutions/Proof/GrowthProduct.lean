module

public import HopfSolutions.Proof.GrowthWeights

/-! Multiplication with three potentially different angular weights and projection only after the Taylor convolution. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Growth

open Tracks Passage Spectral

variable {x y t s r a' b' c A B C D L M : ℝ} {I : Set ℝ} {f g ρ : ℝ → ℝ}
variable {u : ℝ → ℂ} {z v w : ℂ} {m k d : ℕ} {i : Channel} {n : ℤ}
variable {p q j : ℤ → ℝ} {F G H : ℕ → ℤ → ℂ} {u₀ v₀ w₀ : Jet}
open Wiener

lemma product_at (hf : Bounded m r p F A) (hg : Bounded m r q G B) (hr : 0 < r)
    (hp : ∀ n, 1 ≤ p n) (hq : ∀ n, 1 ≤ q n) (hj : ∀ n, 1 ≤ j n)
    (hw : ∀ n l, j (n+l) ≤ p n * q l)
    (hk : k ≤ m) (hd : d ≤ m) (S : Finset ℤ) :
    ∑ n ∈ S, j n * ‖conv (F k) (G d) n‖ * r^(k+d) ≤ amount p r F k * amount q r G d := by
  have h₁ := hf.sizes hr.le hp hk
  have h₂ := hg.sizes hr.le hq hd
  have ht := major_sum h₁ h₂ (size_nn hr.le hp F k) (size_nn hr.le hq G d)
  have hb (n : ℤ) : j n * ‖conv (F k) (G d) n‖ * r^(k+d) ≤
      major (size p r F k) (size q r G d) n := by
    have h₃ := (prod_summable (hf.summed hr hp hk) (hg.summed hr hq hd)).norm.subtype (fun p => p ∈ total ⁻¹' {n})
    have h₄ := (h₁.mul_of_nonneg h₂ (size_nn hr.le hp F k) (size_nn hr.le hq G d)).subtype
      (fun p => p ∈ total ⁻¹' {n})
    rw [conv_fiber]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm h₃)
      (zero_le_one.trans (hj n))) (by positivity)).trans
    rw [← tsum_mul_left,← tsum_mul_right]
    apply ((h₃.mul_left (j n)).mul_right _).tsum_le_tsum _ h₄
    intro b
    have hv : j n ≤ p b.val.1*q b.val.2 :=
      (congrArg j (fiber_sum b).symm).le.trans (hw _ _)
    dsimp only [Function.comp_apply]
    rw [norm_mul,pow_add,size,size]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv
      (show 0 ≤ ‖F k b.val.1‖ * ‖G d b.val.2‖ by positivity))
      (show 0 ≤ r^k*r^d by positivity)).trans_eq
    ring
  exact (Finset.sum_le_sum fun n _ => hb n).trans
    ((ht.summable.sum_le_tsum _ (fun n _ =>
      (mul_nonneg (mul_nonneg (zero_le_one.trans (hj n)) (norm_nonneg _))
        (pow_pos hr _).le).trans (hb n))).trans_eq ht.tsum_eq)

lemma Bounded.product (hf : Bounded m r p F A) (hg : Bounded m r q G B) (hr : 0 < r)
    (hp : ∀ n, 1 ≤ p n) (hq : ∀ n, 1 ≤ q n) (hj : ∀ n, 1 ≤ j n)
    (hw : ∀ n l, j (n+l) ≤ p n * q l) :
    Bounded m r j (Spectral.product F G) (A*B) := by
  intro S
  rw [arrange]
  let u := amount p r F
  let v := amount q r G
  calc
    _ ≤ ∑ d ∈ Finset.range (m+1), ∑ k ∈ Finset.range (d+1), u k * v (d-k) := by
      apply Finset.sum_le_sum
      intro d hd
      have hd' := Nat.le_of_lt_succ (Finset.mem_range.mp hd)
      apply le_trans (b := ∑ n ∈ S, ∑ k ∈ Finset.range (d+1),
        j n * ‖conv (F k) (G (d-k)) n‖ * r^d)
      · apply Finset.sum_le_sum
        intro n _
        rw [size,Spectral.product,Finset.sum_apply,← Finset.sum_mul,← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (norm_sum_le ..) (zero_le_one.trans (hj n))) (by positivity)
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro k hk
      have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have ht := product_at hf hg hr hp hq hj hw (hk'.trans hd') (show d-k ≤ m by omega) S
      rwa [Nat.add_sub_of_le hk'] at ht
    _ ≤ (∑ k ∈ Finset.range (m+1), u k) * ∑ l ∈ Finset.range (m+1), v l := by
      rw [Finset.sum_range_diag_flip _ (fun i j => u i*v j),Finset.sum_mul]
      apply Finset.sum_le_sum
      intro k _
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le ..))
        (fun l _ _ => mul_nonneg (amount_nn hr.le hp _ _) (amount_nn hr.le hq _ _))
    _ ≤ _ := mul_le_mul (hf.total hr.le hp) (hg.total hr.le hq)
      (Finset.sum_nonneg (fun _ _ => amount_nn hr.le hq _ _)) hf.nn

end Growth
end DelayedHopf
