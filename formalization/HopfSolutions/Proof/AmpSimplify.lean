module

public import HopfSolutions.Proof.AmpPrice

/-! Control of the cubic losses on the bootstrap interval. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Amplify

open Tracks Spectral Passage Growth
variable {a : Data} {b : Setup} {η χ χ₀ c h k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X : Space} {u : Trajectory} {i : Channel} {j n : ℤ} {d m : ℕ} {S : Finset ℤ}
variable {P Q J W : Jet} {U V : ℝ → Jet} {I : Set ℝ} {f g : ℕ → ℂ}

open Fast Band
variable {T₁ ε δ H L₀ A₀ B₀ K₀ : ℝ} {ζ : ℂ} {F : Fast.System}
variable {Y Z : ℝ → Jet} {q : ℝ → ℂ}

variable {E e : ℝ}
namespace Stage
variable (h₀ : Stage K e w E ε)
include h₀

lemma price (hc : c ≤ K*e) (hm : 0 ≤ M) (hm' : M ≤ K) (hB : B ∈ Icc 0 (K*e))
    (hH : H ≤ K*e) :
    errorRate p c M B (E+ε) w E ε H ≤
      (p+growthCost K*(e+w^2))*E + growthCost K*e*w := by
  obtain ⟨hk,⟨he,he'⟩,⟨hw,hw'⟩,⟨hE,_⟩,⟨ht,ht'⟩⟩ := id h₀
  have hv := size_pos K
  have h₁ := hB.1
  have hu : (E+ε+(B+w))^2 ≤ sizeCost K*2 := by
    apply (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (add_le_add hB.2 le_rfl)) 2).trans
    apply h₀.sum_sq.trans
    exact mul_le_mul_of_nonneg_left (by nlinarith only [he',hw,hw']) hv.le
  have h₂ := mul_le_mul (mul_le_mul hm' hu (sq_nonneg _) hk.le) ht' ht (by positivity)
  have h₃ : M*B^2*w ≤ K^3*e*w := by
    have hh := pow_le_pow_left₀ h₁ hB.2 2
    rw [mul_pow] at hh
    have hl := hh.trans (mul_le_mul_of_nonneg_left (pow_le_of_le_one he he' (by decide : 2 ≠ 0))
      (sq_nonneg K))
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul hm' hl (sq_nonneg _) hk.le).trans_eq (by ring)) hw
  have h₄ : M*w^2*B ≤ K^2*e*w := by
    apply (mul_le_mul (mul_le_mul hm' (pow_le_of_le_one hw hw' (by decide : 2 ≠ 0))
      (sq_nonneg _) hk.le) hB.2 h₁ (by positivity)).trans_eq
    ring
  have h₅ : 12*K*sizeCost K + 6*K^3 + 6*K^2 + 2*K ≤ growthCost K := by
    unfold growthCost
    linarith only [show 0 ≤ K*sizeCost K by positivity,show 0 ≤ K^3 by positivity,sq_nonneg K,hk]
  unfold errorRate
  linarith only [h₂,h₃,h₄,mul_le_mul_of_nonneg_right hH hw,
    mul_le_mul_of_nonneg_right (h₀.hrate hc hm hm' hB) hE,
    mul_le_mul_of_nonneg_right h₅ (mul_nonneg he hw)]

end Stage

end Amplify
end DelayedHopf
