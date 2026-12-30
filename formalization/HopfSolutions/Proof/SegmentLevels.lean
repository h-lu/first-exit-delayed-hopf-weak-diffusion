module

public import HopfSolutions.Proof.RadialOuter

/-! Uniform bounds chosen before the radius slope and the singularity clearance. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Segment

open Passage Tracks Spectral Carrier Scaled Modal
open DelayedHopf.Growth hiding amp

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ}

def entryCost (ρ L : ℝ) := (L+8*L^4)*amp ρ^3
def slaveLimit (a : Data) (ρ L : ℝ) := slaveCost a L (entryCost ρ L)
def forcingLimit (a : Data) (ρ L : ℝ) := carrierCost L (slaveLimit a ρ L)

/-- C is the comparison-disk bound, K bounds the provisional scaled fields,
L bounds the local coefficients, and H suffices in both scalar estimates. -/
structure Levels (a : Data) (χ₀ ρ κ C K L H : ℝ) : Prop where
  phase : 0 < χ₀
  pos : 0 < ρ
  disk : 0 < κ
  coeff : 0 < C
  field : 1 ≤ K
  base : K ≤ L
  main : 2*C ≤ L
  beta : 1+χ₀ ≤ L
  third : (1+χ₀)/‖8*a.Λ‖ ≤ L
  cost : spatialFactor a κ ≤ L
  speed : speedCost a χ₀ (2*C) ≤ L
  high : highCost a χ₀ K ≤ L
  extend : L ≤ H
  lambda : ‖a.lam‖ ≤ H
  variation : (4/κ+1)*C ≤ H
  regular : L*amp ρ ≤ H
  source : forcingLimit a ρ L ≤ H
  away : forcingLimit a ρ L * amp ρ^5 * 2 ≤ H

theorem levels (a : Data) (hχ : 0 < χ₀) (hρ : 0 < ρ) (hk : 0 < κ)
    (hC : 0 < C) (hK : 1 ≤ K) (D : ℝ) :
    ∃ L H, D ≤ L ∧ Levels a χ₀ ρ κ C K L H := by
  let L := max D (max K (max (2*C) (max (1+χ₀) (max ((1+χ₀)/‖8*a.Λ‖)
    (max (spatialFactor a κ) (max (speedCost a χ₀ (2*C)) (highCost a χ₀ K)))))))
  let H := max L (max ‖a.lam‖ (max ((4/κ+1)*C) (max (L*amp ρ)
    (max (forcingLimit a ρ L) (forcingLimit a ρ L * amp ρ^5 * 2)))))
  refine ⟨L,H,le_max_left ..,hχ,hρ,hk,hC,hK,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | unfold H | unfold L
  all_goals repeat' first | exact le_max_left .. | exact le_max_right .. | apply le_max_of_le_right

namespace Levels
variable (h : Levels a χ₀ ρ κ C K L H)
include h

lemma Kpos : 0 < K := zero_lt_one.trans_le h.field
lemma Lpos : 0 < L := h.Kpos.trans_le h.base
lemma Hpos : 0 < H := h.Lpos.trans_le h.extend
lemma Hge : 1 ≤ H := (h.field.trans h.base).trans h.extend
lemma entry : 0 ≤ entryCost ρ L := by
  have := h.Lpos
  have := amp_pos h.pos
  unfold entryCost; positivity

lemma slave (ha : a.Valid) : 0 ≤ slaveLimit a ρ L := by
  have := slaveFee_nn h.Lpos.le
  have := ha.p_pos
  have := ratio_one ha
  exact add_nonneg h.entry (by positivity)

lemma forcing (ha : a.Valid) : 0 ≤ forcingLimit a ρ L := by
  have := h.slave ha
  have := h.Lpos
  unfold forcingLimit carrierCost nonlinearCost
  positivity

end Levels

end Segment
end DelayedHopf
