module

public import HopfSolutions.Proof.GrowthPoly

/-! The shrinking-radius term in the one-sided differential inequality for a polynomial. -/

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

lemma pnorm_cont (m : ℕ) (hr : ContinuousOn ρ I)
    (h : ∀ d, d ≤ m → ContinuousOn (fun t => U t d) I) :
    ContinuousOn (fun t => pnorm m (ρ t) (U t)) I := by
  unfold pnorm
  exact continuousOn_finsetSum _ fun d hd =>
    (h d (Nat.le_of_lt_succ (Finset.mem_range.mp hd))).norm.mul (hr.pow _)

lemma radius_pow (hr : 0 < r) (d : ℕ) (A : ℝ) :
    (d:ℝ)*r^(d-1)*A = A/r*((d:ℝ)*r^d) := by
  cases d with
  | zero => simp
  | succ d =>
    rw [Nat.succ_sub_one,pow_succ]
    field_simp

lemma pnorm_support (hx : x ∈ I) (hr : ∀ y ∈ I, 0 < ρ y)
    (hρ : HasDerivWithinAt ρ A I x)
    (hf : ∀ d, d ≤ m → HasDerivWithinAt (fun t => U t d) (z*U x d+P d) I x) :
    Support (fun y => pnorm m (ρ y) (U y)) I x
      (z.re * pnorm m (ρ x) (U x) + pnorm m (ρ x) P + A/ρ x * moment m (ρ x) (U x)) := by
  unfold pnorm moment
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Support.sum
  intro d hd
  have he := (modulus (hf d (Nat.le_of_lt_succ (Finset.mem_range.mp hd)))).mul
    (hρ.pow d) (fun y hy => pow_nonneg (hr y hy).le _) hx
  refine he.le (le_of_eq ?_)
  rw [Pi.pow_apply,radius_pow (hr x hx)]
  ring

def spatial (v w : ℂ) (P : ℕ → ℂ) := v • gradient P + w • gradient (gradient P)

def loss (m : ℕ) (r : ℝ) (v w : ℂ) := ‖v‖ + ‖w‖ * m/r

lemma loss_nn (hr : 0 < r) (m v w) : 0 ≤ loss m r v w := by unfold loss; positivity

lemma spatial_le (h : ∀ d, m < d → P d = 0) (hr : 0 < r) (v w : ℂ) :
    pnorm m r (spatial v w P) ≤ loss m r v w/r * moment m r P := by
  apply (pnorm_add hr.le _ _ _).trans
  rw [pnorm_scale,pnorm_scale,loss,add_div,add_mul]
  apply add_le_add
  · rw [← gradient_id (h _ (by omega))]
    exact le_of_eq (by field_simp)
  calc
    _ = ‖w‖/r^2 * (r^2 * pnorm m r (gradient (gradient P))) := by field_simp
    _ ≤ ‖w‖/r^2 * (m * moment m r P) := mul_le_mul_of_nonneg_left
      (gradient2_le h hr.le) (by positivity)
    _ = _ := by field_simp

lemma spatial_support (hx : x ∈ I) (hr : ∀ y ∈ I, 0 < ρ y)
    (hρ : HasDerivWithinAt ρ A I x)
    (hs : ∀ d, m < d → U x d = 0)
    (hf : ∀ d, d ≤ m → HasDerivWithinAt (fun t => U t d)
      (z*U x d + (spatial v w (U x) d + P d)) I x) :
    Support (fun y => pnorm m (ρ y) (U y)) I x
      (z.re * pnorm m (ρ x) (U x) + (A+loss m (ρ x) v w)/ρ x * moment m (ρ x) (U x)
        + pnorm m (ρ x) P) := by
  apply (pnorm_support (U := U) (P := spatial v w (U x)+P) hx hr hρ hf).le
  have hh := (pnorm_add (hr x hx).le m (spatial v w (U x)) P).trans
    (add_le_add (spatial_le hs (hr x hx) v w) le_rfl)
  rw [add_div,add_mul]
  linarith only [hh]

end Growth
end DelayedHopf
