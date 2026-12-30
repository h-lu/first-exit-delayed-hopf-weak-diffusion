module

public import HopfSolutions.Proof.DependExchange

/-! Cauchy estimates for finite sums of absolute values with no dimension factor. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Dependence

open Tracks Cells Passage Metric
variable {a : Data} {b : Setup} {x y s t r k c L M C D A B K R T η χ : ℝ}
variable {z w ξ : ℂ} {i : Channel} {n : ℤ} {d m : ℕ} {u v : Jet} {S : Set ℂ}
variable {U V G : ℂ → Jet} {f g : ℂ → ℤ → ℂ}
variable {ι : Type*} {l : Filter ι} {I : Set ℝ} {h : ℂ → ℂ}

def dual (z : ℂ) := conj z / ‖z‖

lemma dual_norm (z : ℂ) : ‖dual z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [hz,dual]
  simp only [dual,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    Complex.norm_conj,div_self (norm_ne_zero_iff.mpr hz),le_refl]

lemma dual_mul (z : ℂ) : dual z * z = (‖z‖:ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  rw [dual,div_mul_eq_mul_div,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow,sq,mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr
      (norm_ne_zero_iff.mpr hz))]

lemma cauchy_sum {F : ι → ℂ → ℂ} {v : ι → ℂ} {p : ι → ℝ} {T : Finset ι}
    (hr : 0 < r) (hp : ∀ j ∈ T, 0 ≤ p j)
    (hf : ∀ j ∈ T, AnalyticOnNhd ℂ (F j) (closedBall z r))
    (hd : ∀ j ∈ T, HasDerivAt (F j) (v j) z)
    (hb : ∀ w ∈ closedBall z r, ∑ j ∈ T, p j * ‖F j w‖ ≤ A) :
    ∑ j ∈ T, p j * ‖v j‖ ≤ A/r := by
  let c := fun j => (p j:ℂ) * dual (v j)
  let Q := fun w => ∑ j ∈ T, c j * F j w
  have hu : Factor.Bound Q z r A := by
    refine ⟨fun w hw => ?_,fun w hw => ?_⟩
    · exact Finset.analyticAt_fun_sum _ fun j hj =>
        analyticAt_const.mul (hf j hj w hw)
    refine (norm_sum_le ..).trans ((Finset.sum_le_sum ?_).trans (hb w hw))
    intro j hj
    rw [norm_mul,show c j = (p j:ℂ) * dual (v j) from rfl,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (hp j hj)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hp j hj) (dual_norm _))
      (norm_nonneg _)
  have hd' : HasDerivAt Q ((∑ j ∈ T, p j * ‖v j‖ : ℝ):ℂ) z := by
    have hh := HasDerivAt.fun_sum (u := T) (fun j hj => (hd j hj).const_mul (c j))
    simpa only [Q,c,mul_assoc,dual_mul,Complex.ofReal_sum,Complex.ofReal_mul] using hh
  have hl := hu.deriv (z := z) hr (by simp)
  rw [hd'.deriv,Complex.norm_real,Real.norm_eq_abs] at hl
  exact (le_abs_self _).trans hl

end Dependence
end DelayedHopf
