module

public import HopfSolutions.Proof.SpinOffset
public import HopfSolutions.Proof.BandHeat

/-! A first-moment bound for the forcing in the rotating coordinates. -/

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

def forcing (a : Data) (η χ w : ℝ) (ξ : ℂ) (P Q J : Jet) :=
  rows a χ (offset a η χ w (spin ξ P)) + transform a χ ξ Q + transform a χ ξ J

lemma mass_sum (hr : 0 ≤ r) (m P Q n) :
    jetMass m r (P+Q) n ≤ jetMass m r P n + jetMass m r Q n := by
  simpa [total] using total_add hr {n} m P Q

lemma lin_mass (h : Conditions F m r T K c M D) (ht : t ∈ Icc 0 T)
    (hs : Short m P) (n) :
    jetMass m r (F.lin t P) n ≤ c*freq n*jetMass m r P n := by
  rw [jet_eq,jet_eq,mul_add,mul_left_comm (c*freq n),mul_left_comm (c*freq n) (freq n)]
  exact add_le_add (mul_le_mul_of_nonneg_left (Shift.lin_mode h.radius hs
    (h.cost _ ht .direct n)) (freq_pos n).le) (mul_le_mul_of_nonneg_left
    (Shift.lin_mode h.radius hs (h.cost _ ht .reflected n)) (freq_pos n).le)

def surcharge (a : Data) (η χ w c : ℝ) (n : ℤ) :=
  4*cond a*(fee a η χ w n + c*freq n)

lemma forcing_mass (ha : a.Valid) (hc : |χ| ≤ 1) (h : Conditions F m r T K c M D)
    (ht : t ∈ Icc 0 T) (hs : Short m P) (hξ : ‖ξ‖ = 1) (η w J n) :
    jetMass m r (forcing a η χ w ξ P (F.lin t P) J) n ≤
    surcharge a η χ w c n * jetMass m r (transform a χ ξ P) n +
    jetMass m r (transform a χ ξ J) n := by
  have hr := h.radius.le
  apply (mass_sum hr ..).trans
  apply add_le_add_left
  apply (mass_sum hr ..).trans
  apply (add_le_add (transfer hr m (pair_upper ha hc _ _))
    (upper ha hc hr hξ _ _ _)).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left (offset_mass ha hc hr _ _ _ _ _) (by norm_num))
    (mul_le_mul_of_nonneg_left (lin_mass h ht hs n) (by norm_num))).trans
  rw [spin_mass hξ,← mul_add,← add_mul]
  have hh : 0 ≤ fee a η χ w n + c*freq n := by
    have := heat_nn a η
    have := square_nn n
    have := phase_nn χ n
    have := h.drift
    have := freq_pos n
    unfold fee
    positivity
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (lower ha hc hr hξ P n m) hh) (show (0:ℝ) ≤ 4 by norm_num)).trans_eq
      (by unfold surcharge; ring)

end Spin
end DelayedHopf
