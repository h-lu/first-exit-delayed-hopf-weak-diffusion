module

public import HopfSolutions.Proof.GrowthSupport

/-! The spatial polynomial norm and its degree moment N. Both act on the projected coefficients only. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Growth

open Tracks Passage Spectral

variable {x y t s r a' b' c A B C D L M : ℝ} {I : Set ℝ} {f g h ρ : ℝ → ℝ}
variable {u : ℝ → ℂ} {z v w : ℂ} {m k d : ℕ} {i : Channel} {n : ℤ}
variable {P Q H : ℕ → ℂ} {U V : ℝ → ℕ → ℂ} {u₀ v₀ w₀ : Jet}

def pnorm (m : ℕ) (r : ℝ) (P : ℕ → ℂ) :=
  ∑ d ∈ Finset.range (m+1), ‖P d‖ * r^d

def moment (m : ℕ) (r : ℝ) (P : ℕ → ℂ) :=
  ∑ d ∈ Finset.range (m+1), (d:ℝ) * ‖P d‖ * r^d

def gradient (P : ℕ → ℂ) (d : ℕ) : ℂ :=
  ((d:ℂ)+1)*P (d+1)

lemma pnorm_nn (hr : 0 ≤ r) (m P) : 0 ≤ pnorm m r P := by unfold pnorm; positivity
lemma moment_nn (hr : 0 ≤ r) (m P) : 0 ≤ moment m r P := by unfold moment; positivity

lemma pnorm_le (hr : 0 ≤ r) (h : ∀ d, d ≤ m → ‖P d‖ ≤ ‖Q d‖) :
    pnorm m r P ≤ pnorm m r Q :=
  Finset.sum_le_sum fun _ hd => mul_le_mul_of_nonneg_right
    (h _ (Nat.le_of_lt_succ (Finset.mem_range.mp hd))) (pow_nonneg hr _)

lemma pnorm_mono (P : ℕ → ℂ) (m : ℕ) (hr : 0 ≤ r) (hs : r ≤ s) :
    pnorm m r P ≤ pnorm m s P :=
  Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hr hs _) (norm_nonneg _)

lemma pnorm_scale (m : ℕ) (r : ℝ) (P : ℕ → ℂ) (z : ℂ) :
    pnorm m r (z • P) = ‖z‖ * pnorm m r P := by
  simp only [pnorm,Finset.mul_sum,Pi.smul_apply,smul_eq_mul,norm_mul,mul_assoc]

lemma pnorm_add (hr : 0 ≤ r) (m : ℕ) (P Q : ℕ → ℂ) :
    pnorm m r (P+Q) ≤ pnorm m r P + pnorm m r Q := by
  unfold pnorm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (norm_add_le ..) (pow_nonneg hr _)

lemma pnorm_point (hr : 0 ≤ r) (hd : d ≤ m) (P) : ‖P d‖ * r^d ≤ pnorm m r P :=
  Finset.single_le_sum (f := fun j => ‖P j‖ * r^j) (fun _ _ => by positivity)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))

lemma moment_le (hr : 0 ≤ r) (m P) : moment m r P ≤ m*pnorm m r P := by
  unfold moment pnorm
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)) (by positivity)

lemma gradient_norm (P : ℕ → ℂ) (d : ℕ) :
    ‖gradient P d‖ = ((d:ℝ)+1)*‖P (d+1)‖ := by
  rw [gradient,norm_mul,← Nat.cast_one (R := ℂ),← Nat.cast_add,Complex.norm_natCast]
  push_cast
  rfl

lemma gradient_id (h : P (m+1) = 0) (r : ℝ) : r * pnorm m r (gradient P) = moment m r P := by
  unfold pnorm moment
  rw [Finset.mul_sum,Finset.sum_range_succ' (fun d => (d:ℝ)*‖P d‖*r^d),
    Finset.sum_range_succ]
  simp only [gradient_norm,h,norm_zero,mul_zero,zero_mul,add_zero,Nat.cast_zero,Nat.cast_succ]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma gradient2_le (h : ∀ d, m < d → P d = 0) (hr : 0 ≤ r) :
    r^2 * pnorm m r (gradient (gradient P)) ≤ m * moment m r P := by
  have ht : gradient P (m+1) = 0 := by rw [gradient,h _ (by omega),mul_zero]
  rw [sq,mul_assoc,gradient_id ht,← gradient_id (h _ (by omega)),mul_left_comm (m:ℝ)]
  exact mul_le_mul_of_nonneg_left (moment_le hr _ _) hr

end Growth
end DelayedHopf
