module

public import HopfSolutions.Proof.SatEarly

/-! Comparison of the transient exponential, the spatial tail and the logistic sensitivity. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Saturate

open Tracks Spectral Passage Growth
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X : Space} {u : Trajectory} {i : Channel} {j n : ℤ} {d m : ℕ} {S : Finset ℤ}
variable {P Q J W : Jet} {U V : ℝ → Jet} {I : Set ℝ} {f g : ℕ → ℂ}

open Fast Band
variable {T₁ ε δ H L₀ A₀ B₀ K₀ : ℝ} {ζ : ℂ} {F : Fast.System}
variable {Y Z : ℝ → Jet} {q : ℝ → ℂ}
variable {α β₀ γ e d₀ d₁ v₀ : ℝ} {ξ ζ₀ z₀ z₁ c₀ c₁ : ℂ}
variable {V₀ : Variations} {I₀ : Set ℝ} {S₀ : Finset ℤ}

open Amplify
variable {Z h h₀ g₀ C C₀ C₁ C₅ B₁ K₁ M₁ D₀ ρ₀ ι : ℝ}
variable {C₆ : Covers}

def weightCost (p v : ℝ) := (2+v^2)^2/(p^2*v^2)

lemma weightCost_pos (hp : 0 < p) (hv : 0 < v) : 0 < weightCost p v := by
  unfold weightCost
  positivity

lemma late_weight (hp : 0 < p) (hl : 0 ≤ l) (hP : B ∈ Icc p 2) (hv : 0 < v) :
    Spin.fall p l ≤ weightCost p v*Logistic.weight B
      (Logistic.curve B (v*Real.exp (p*l))) := by
  let y := Real.exp (p*l)
  have hy : 1 ≤ y := Real.one_le_exp (mul_nonneg hp.le hl)
  have hy' : 0 < y := Real.exp_pos _
  have h₁ : Spin.fall p l = 1/y^2 := by
    rw [Spin.fall,one_div,show -2*p*l = -(p*l+p*l) by ring,Real.exp_neg,Real.exp_add]
    rw [sq y]
  have h₂ := hp.trans_le hP.1
  rw [h₁,weightCost,Logistic.weight_curve h₂]
  change 1/y^2 ≤ (2+v^2)^2 / (p^2*v^2)*(B^2*(v*y)^2/(B+(v*y)^2)^2)
  have h₃ : B+(v*y)^2 ≤ (2+v^2)*y^2 := by
    nlinarith only [hP.2,hy]
  field_simp
  have h₄ := mul_le_mul (pow_le_pow_left₀ hp.le hP.1 2)
    (pow_le_pow_left₀ (by positivity) h₃ 2) (by positivity) (by positivity)
  linarith only [h₄]

lemma fourth (he : 0 < η) : (η^(1/4:ℝ))^4 = η := by
  rw [← Real.rpow_mul_natCast he.le]
  norm_num

lemma fade (he : 0 < η) (p l : ℝ) :
    √η * Real.exp (-(3*p/2)*l) ≤ η^(1/4:ℝ)*(Spin.fall p l+η) := by
  let y := Real.exp (-(p/2)*l)
  have hy : 0 < y := Real.exp_pos _
  have h₁ : Real.exp (-(3*p/2)*l) = y^3 := by
    rw [show -(3*p/2)*l = 3*(-(p/2)*l) by ring]
    simpa [y] using Real.exp_nat_mul (-(p/2)*l) 3
  have h₂ : Spin.fall p l = y^4 := by
    rw [Spin.fall,show -2*p*l = 4*(-(p/2)*l) by ring]
    simpa [y] using Real.exp_nat_mul (-(p/2)*l) 4
  rw [h₁,h₂,← Fast.quarter_sq he,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total (η^(1/4:ℝ)) y with h|h
  · exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ y^3)).trans
      (by rw [← pow_succ']; exact le_add_of_nonneg_right he.le)
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.le h 3) (by positivity)).trans
  rw [← pow_succ',fourth he]
  exact le_add_of_nonneg_left (by positivity)

end Saturate
end DelayedHopf
