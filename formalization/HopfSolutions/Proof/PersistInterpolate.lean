module

public import HopfSolutions.Proof.PersistNodes

/-! Quantitative propagation of smallness from real grid values to a smaller complex disk. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Persist

open Logistic
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X Y : Space} {u : Trajectory} {d m n : ℕ} {V : Variations} {J : Covers}
variable {P h ε δ C H h₀ h₁ g₀ C₀ C₁ C₅ K₀ K₁ M₀ M₁ D₀ ρ₀ : ℝ}
variable {U : ℝ → Jet} {S : Finset ℤ} {ζ ξ : ℂ} {f g : ℂ → ℂ}

lemma interpolate (hr : 0 < r) (hR : 24*r ≤ R/4)
    (hn : n ≤ 24) (hf : Factor.Bound f 0 R B) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hg : ∀ i : ℕ, i < n → ‖f (node r i)‖ ≤ A) (hz : ‖ζ‖ ≤ r) :
    ‖f ζ‖ ≤ 101^n*(A+B*(r/R)^n) := by
  have hR' : 0 < R := by linarith
  induction n generalizing f A B with
  | zero =>
    rw [pow_zero,pow_zero,mul_one,one_mul]
    exact (hf.le _ (by rw [Metric.mem_closedBall,dist_zero_right]; linarith)).trans
      (le_add_of_nonneg_left hA)
  | succ n ih =>
    have hl := Nat.le_of_succ_le hn
    have hn' : (n:ℝ) ≤ 24 := by exact_mod_cast hl
    have hp : ‖node r n‖ ≤ R/2 := by
      rw [node_norm hr.le]
      linarith only [hR,hR',mul_le_mul_of_nonneg_right hn' hr.le]
    have hn₀ := hg n (Nat.lt_succ_self _)
    have hh := ih hl (divided_disk hf hR' hr.le hp) (by positivity : 0 ≤ 2*A) (by positivity)
      (fun i hi => divided_small hr.le (node_sep hr.le hi) hn₀ (hg i (Nat.lt_succ_of_lt hi)))
    exact (node_back hr.le hl hz f).trans ((add_le_add hn₀
      (mul_le_mul_of_nonneg_left hh (by norm_num))).trans (node_cost hA hB (by positivity) n))

lemma interpolate_real (hr : 0 < r) (hR : 24*r ≤ R/4)
    (hf : Factor.Bound f 0 R B) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hg : ∀ x : ℝ, |x| ≤ R/4 → ‖f x‖ ≤ A) (hz : ‖ζ‖ ≤ r) :
    ‖f ζ‖ ≤ 101^24*(A+B*(r/R)^24) := by
  refine interpolate hr hR le_rfl hf hA hB (fun i hi => hg _ ?_) hz
  rw [abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ 24 by exact_mod_cast hi.le) hr.le).trans hR

end Persist
end DelayedHopf
