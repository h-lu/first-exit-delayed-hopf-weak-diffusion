module

public import HopfSolutions.Proof.SpinEigen

/-! The stable rows at zero and at each nonzero mode, with the spectral gap explicit. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Spin

open Tracks Spectral Passage Growth
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X : Space} {u : Trajectory} {i : Channel} {j n : ℤ} {d m : ℕ} {S : Finset ℤ}
variable {P Q J W : Jet} {U V : ℝ → Jet} {I : Set ℝ} {f g : ℕ → ℂ}

open Fast Band
variable {T₁ ε δ H L₀ A₀ B₀ K₀ : ℝ} {ζ : ℂ} {F : Fast.System}
variable {Y Z : ℝ → Jet} {q : ℝ → ℂ}
variable {α β₀ γ e d₀ d₁ v₀ : ℝ} {ξ ζ₀ z₀ z₁ c₀ c₁ : ℂ}
variable {V₀ : Variations} {I₀ : Set ℝ} {S₀ : Finset ℤ}

lemma diagonal (ha : a.Valid) (χ i n x y) :
    diag χ i n * leading a χ i n x y +
      swap a χ i n * leading a χ i.other n y x =
    eigen a i n * (diag χ i n*x + swap a χ i n*y) := by
  by_cases hn : n = 0
  · subst n
    cases i <;> simp [leading,diag,swap,eigen,reaction,Channel.coeff,Channel.other,
      square,beta] <;> ring
  have h₁ : (square n:ℂ) - a.p*mix a n = root a n := by exact_mod_cast (identities ha hn).1
  have h₂ : (mix a n:ℂ)*(square n + root a n) = a.p := by exact_mod_cast (identities ha hn).2
  cases i <;> simp [leading,diag,swap,eigen,reaction,Channel.coeff,Channel.other,
    hn,Data.Λ]
  · linear_combination Complex.I*x*h₁ + y*h₂ -
      mix a n*(square n + root a n)*y*Complex.I_sq
  · linear_combination -Complex.I*x*h₁ + y*h₂ -
      mix a n*(square n + root a n)*y*Complex.I_sq

lemma eigen_re (hn : n ≠ 0) (a : Data) (i : Channel) :
    (eigen a i n).re = -a.p*(1+square n) := by
  cases i <;> simp [eigen,hn,Channel.coeff]

lemma eigen_zero (ha : a.Valid) (i : Channel) : (eigen a i 0).re ≤ 0 := by
  have h := ha.p_pos
  cases i <;> simp [eigen]; linarith

lemma bounds (ha : a.Valid) (hc : |χ| ≤ 1) (i n) :
    ‖diag χ i n‖ ≤ 2 ∧ ‖swap a χ i n‖ ≤ 2 := by
  by_cases hn : n = 0
  · have hh := Field.beta_cap hc
    norm_num at hh
    cases i <;> norm_num [diag,swap,hn,hh]
  have hh := mix_range ha hn
  simp only [diag,swap,ite_eq_right hn,Scaled.coeff_abs,norm_mul,
    Complex.norm_I,one_mul,Complex.norm_real,Real.norm_of_nonneg hh.1]
  exact ⟨by norm_num,hh.2.trans (ha.p_lt_one.le.trans one_le_two)⟩

end Spin
end DelayedHopf
