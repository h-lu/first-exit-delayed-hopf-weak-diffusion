module

public import HopfSolutions.Proof.BandTangent

/-! A uniform two-channel diagonalization of the limiting real linearization. -/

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

def square (n : ℤ) := (n:ℝ)^2
def root (a : Data) (n : ℤ) := √(square n ^ 2 - a.p^2)
def mix (a : Data) (n : ℤ) := a.p/(square n + root a n)

lemma square_nn (n) : 0 ≤ square n := sq_nonneg _
lemma square_one (hn : n ≠ 0) : 1 ≤ square n := by
  have h : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |n| by have := abs_pos.mpr hn; omega)
  rw [square,← sq_abs]
  nlinarith

lemma root_sq (ha : a.Valid) (hn : n ≠ 0) :
    root a n ^ 2 = square n ^ 2 - a.p ^ 2 :=
  Real.sq_sqrt (by nlinarith only [square_one hn,ha.p_pos,ha.p_lt_one])

lemma mix_range (ha : a.Valid) (hn : n ≠ 0) : mix a n ∈ Icc 0 a.p := by
  have h := (square_one hn).trans (le_add_of_nonneg_right
    (show 0 ≤ root a n from Real.sqrt_nonneg _))
  exact ⟨(div_pos ha.p_pos (zero_lt_one.trans_le h)).le,div_le_self ha.p_pos.le h⟩

lemma identities (ha : a.Valid) (hn : n ≠ 0) :
    square n - a.p*mix a n = root a n ∧ mix a n*(square n + root a n) = a.p := by
  have h := add_pos_of_pos_of_nonneg (zero_lt_one.trans_le (square_one hn))
    (show 0 ≤ root a n from Real.sqrt_nonneg _)
  refine ⟨?_,div_mul_cancel₀ _ h.ne'⟩
  rw [mix]
  field_simp
  linarith only [root_sq ha hn]

def diag (χ : ℝ) (i : Channel) (n : ℤ) :=
  if n = 0 then match i with
    | .direct => (1:ℂ)
    | .reflected => beta χ
  else 1

def swap (a : Data) (χ : ℝ) (i : Channel) (n : ℤ) :=
  if n = 0 then match i with
    | .direct => (1:ℂ)
    | .reflected => -conj (beta χ)
  else i.coeff (Complex.I * mix a n)

def eigen (a : Data) (i : Channel) (n : ℤ) : ℂ :=
  if n = 0 then match i with
    | .direct => -2*a.p
    | .reflected => 0
  else -a.p*(1+square n) + i.coeff (Complex.I*root a n)

def reaction (a : Data) (χ : ℝ) (i : Channel) (n : ℤ) : ℂ :=
  if n = 0 then i.coeff (beta χ)*a.p else a.p

def leading (a : Data) (χ : ℝ) (i : Channel) (n : ℤ) (x y : ℂ) :=
  -i.coeff a.Λ * square n * x - reaction a χ i n*(x+y)

end Spin
end DelayedHopf
