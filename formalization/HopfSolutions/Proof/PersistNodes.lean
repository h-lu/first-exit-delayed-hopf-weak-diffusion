module

public import HopfSolutions.Proof.PersistDivide

/-! Separation and reconstruction on the finite real interpolation grid. -/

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

def node (r : ℝ) (n : ℕ) : ℂ := ((n:ℝ)*r:ℝ)

lemma node_norm (hr : 0 ≤ r) (n) : ‖node r n‖ = n*r := by
  rw [node,Complex.norm_real,Real.norm_of_nonneg (by positivity)]

lemma node_sep (hr : 0 ≤ r) (hm : m < n) : r ≤ ‖node r m-node r n‖ := by
  have h : (m:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast hm
  rw [norm_sub_rev,node,node,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact (show r ≤ n*r-m*r by nlinarith only [mul_le_mul_of_nonneg_right h hr]).trans
    (le_abs_self _)

lemma node_back (hr : 0 ≤ r) (hn : n ≤ 24) (hz : ‖ζ‖ ≤ r) (f : ℂ → ℂ) :
    ‖f ζ‖ ≤ ‖f (node r n)‖ + 25*‖divided f r (node r n) ζ‖ := by
  have h : (n:ℝ) ≤ 24 := by exact_mod_cast hn
  apply (norm_le_norm_sub_add _ (f (node r n))).trans
  rw [add_comm,← slope_eq,divided_norm hr,← mul_assoc]
  have hu := (norm_sub_le ζ (node r n)).trans (add_le_add hz (node_norm hr n).le)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hu.trans (by
    linarith only [mul_le_mul_of_nonneg_right h hr])) (norm_nonneg _))

lemma node_cost (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 0 ≤ t) (n : ℕ) :
    A+25*(101^n*(2*A+(4*B*t)*t^n)) ≤ 101^(n+1)*(A+B*t^(n+1)) := by
  rw [pow_succ,pow_succ]
  have h : (1:ℝ) ≤ 101^n := one_le_pow₀ (by norm_num)
  linarith only [le_mul_of_one_le_left hA h, show 0 ≤ 101^n*A by positivity,
    show 0 ≤ 101^n*B*t^n*t by positivity]

end Persist
end DelayedHopf
