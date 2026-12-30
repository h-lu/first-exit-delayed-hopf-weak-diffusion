module

public import HopfSolutions.Proof.GrowthEquation

/-! First-moment norms with bounded increasing weights for taking the limit in the angular harmonics. -/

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

def Bounded (m : ℕ) (r : ℝ) (p : ℤ → ℝ) (F : ℕ → ℤ → ℂ) (A : ℝ) :=
  ∀ S : Finset ℤ, ∑ n ∈ S, p n * pnorm m r (fun d => F d n) ≤ A

def size (p : ℤ → ℝ) (r : ℝ) (F : ℕ → ℤ → ℂ) (d : ℕ) (n : ℤ) :=
  p n * ‖F d n‖ * r^d

def amount (p : ℤ → ℝ) (r : ℝ) (F : ℕ → ℤ → ℂ) (d : ℕ) := ∑' n, size p r F d n

lemma arrange (m : ℕ) (r : ℝ) (p : ℤ → ℝ) (F : ℕ → ℤ → ℂ) (S : Finset ℤ) :
    ∑ n ∈ S, p n * pnorm m r (fun d => F d n) =
    ∑ d ∈ Finset.range (m+1), ∑ n ∈ S, size p r F d n := by
  simp only [pnorm,Finset.mul_sum,size,mul_assoc]
  rw [Finset.sum_comm]

lemma size_nn (hr : 0 ≤ r) (hp : ∀ n, 1 ≤ p n) (F d) : 0 ≤ size p r F d :=
  fun n => mul_nonneg (mul_nonneg (zero_le_one.trans (hp n)) (norm_nonneg _)) (pow_nonneg hr d)

lemma amount_nn (hr : 0 ≤ r) (hp : ∀ n, 1 ≤ p n) (F d) : 0 ≤ amount p r F d :=
  tsum_nonneg (size_nn hr hp F d)

lemma Bounded.nn (hf : Bounded m r p F A) : 0 ≤ A := by simpa using hf ∅

lemma Bounded.sizes (hf : Bounded m r p F A) (hr : 0 ≤ r) (hp : ∀ n, 1 ≤ p n)
    (hd : d ≤ m) : Summable (size p r F d) := by
  refine summable_of_sum_le (size_nn hr hp F d) (c := A) fun S => ?_
  apply le_trans _ (hf S)
  rw [arrange]
  exact Finset.single_le_sum (f := fun k => ∑ n ∈ S, size p r F k n)
    (fun k _ => Finset.sum_nonneg (fun n _ => size_nn hr hp F k n))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))

lemma Bounded.summed (hf : Bounded m r p F A) (hr : 0 < r) (hp : ∀ n, 1 ≤ p n)
    (hd : d ≤ m) : Summable (F d) := by
  apply ((hf.sizes hr.le hp hd).div_const (r^d)).of_norm_bounded
  intro n
  rw [size,mul_div_cancel_right₀ _ (pow_pos hr _).ne']
  exact le_mul_of_one_le_left (norm_nonneg _) (hp n)

lemma Bounded.total (hf : Bounded m r p F A) (hr : 0 ≤ r) (hp : ∀ n, 1 ≤ p n) :
    ∑ d ∈ Finset.range (m+1), amount p r F d ≤ A := by
  have hh : HasSum (fun n => ∑ d ∈ Finset.range (m+1), size p r F d n)
      (∑ d ∈ Finset.range (m+1), amount p r F d) :=
    hasSum_sum (f := size p r F) (fun _ hd =>
      (hf.sizes hr hp (Nat.le_of_lt_succ (Finset.mem_range.mp hd))).hasSum)
  apply hasSum_le_of_sum_le hh
  intro S
  rw [Finset.sum_comm,← arrange]
  exact hf S

lemma Bounded.add (hf : Bounded m r p F A) (hg : Bounded m r p G B)
    (hr : 0 ≤ r) (hp : ∀ n, 1 ≤ p n) : Bounded m r p (F+G) (A+B) := by
  intro S
  apply le_trans _ (add_le_add (hf S) (hg S))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (pnorm_add hr m (fun d => F d n) (fun d => G d n))
    (zero_le_one.trans (hp n))

lemma Bounded.le (hf : Bounded m r p F A) (h : A ≤ B) : Bounded m r p F B :=
  fun S => (hf S).trans h

end Growth
end DelayedHopf
