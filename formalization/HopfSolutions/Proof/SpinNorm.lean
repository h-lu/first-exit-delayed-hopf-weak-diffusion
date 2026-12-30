module

public import HopfSolutions.Proof.SpinPair

/-! Norm estimates for phase rotation and the two rows in the full first-moment norm. -/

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

def spin (ξ : ℂ) (P : Jet) : Jet := fun i n => (i.coeff (conj ξ)) • P i n
def transform (a : Data) (χ : ℝ) (ξ : ℂ) (P : Jet) := rows a χ (spin ξ P)

lemma spin_apply (ξ P i n d) :
    spin ξ P i n d = i.coeff (conj ξ) * P i n d := rfl

lemma spin_pnorm (hξ : ‖ξ‖ = 1) (P i n m r) :
    pnorm m r (spin ξ P i n) = pnorm m r (P i n) := by
  rw [spin,pnorm_scale,Scaled.coeff_abs,Complex.norm_conj,hξ,one_mul]

lemma spin_mass (hξ : ‖ξ‖ = 1) (P n m r) :
    jetMass m r (spin ξ P) n = jetMass m r P n := by simp only [jet_eq,spin_pnorm hξ]

lemma transfer (hr : 0 ≤ r) (m : ℕ) (hh : ∀ d, ‖P .direct n d‖ + ‖P .reflected n d‖ ≤
    K*(‖Q .direct n d‖ + ‖Q .reflected n d‖)) :
    jetMass m r P n ≤ K*jetMass m r Q n := by
  simp only [jetMass,mul_left_comm K (1+|(n:ℝ)|),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d _
  rw [← mul_assoc K]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hh _) (by positivity)) (by positivity)

lemma upper (ha : a.Valid) (hc : |χ| ≤ 1) (hr : 0 ≤ r) (hξ : ‖ξ‖ = 1)
    (P n m) : jetMass m r (transform a χ ξ P) n ≤ 4*jetMass m r P n :=
  (transfer hr m (pair_upper ha hc (spin ξ P) n)).trans_eq
    (by rw [spin_mass hξ])

lemma lower (ha : a.Valid) (hc : |χ| ≤ 1) (hr : 0 ≤ r) (hξ : ‖ξ‖ = 1)
    (P n m) : jetMass m r P n ≤ cond a*jetMass m r (transform a χ ξ P) n :=
  (spin_mass hξ P n m r).ge.trans (transfer hr m (pair_lower ha hc (spin ξ P) n))

lemma total_upper (ha : a.Valid) (hc : |χ| ≤ 1) (hr : 0 ≤ r) (hξ : ‖ξ‖ = 1)
    (S m P) : total S m r (transform a χ ξ P) ≤ 4*total S m r P := by
  rw [total,total,Finset.mul_sum]
  exact Finset.sum_le_sum fun n _ => upper ha hc hr hξ P n m

lemma total_lower (ha : a.Valid) (hc : |χ| ≤ 1) (hr : 0 ≤ r) (hξ : ‖ξ‖ = 1)
    (S m P) : total S m r P ≤ cond a*total S m r (transform a χ ξ P) := by
  rw [total,total,Finset.mul_sum]
  exact Finset.sum_le_sum fun n _ => lower ha hc hr hξ P n m

end Spin
end DelayedHopf
