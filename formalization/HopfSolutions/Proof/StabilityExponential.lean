module

public import HopfSolutions.Proof.StabilityIntegrated

/-! Gronwall on intervals of order one over eta, including the residual contribution. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Stability

open DampingEnergy LocalPDE Persist Picard
variable {a : Data} {η χ s t r R x y z v δ ε A B C D H K M P c q b m j T : ℝ}
variable {u : Trajectory} {X : Space}
variable {w w' V V' g h e k Z W ξ ζ ω β : ℂ}
variable {U U' Y Y' F F' G G' : ℝ → ℝ → ℂ} {f g₀ h₀ : ℝ → ℂ}

def expense (a : Data) (M : ℝ) := 2*growthCost a M+4*tailCost a M
def budget (a : Data) (M : ℝ) := Real.exp (expense a M)*(8*M^4+1)

lemma expense_pos (ha : a.Valid) (hM : 0 < M) : 0 < expense a M := by
  have := growth_pos ha hM
  have := tail_nn ha M
  unfold expense
  positivity

namespace Trial
variable (p : (Trial a η χ M T Y Y' F F'))
include p

lemma rate (ht : t ∈ Ioo 0 T) :
    2*LocalPDE.work (span η) (Picard.reach η) ((state η χ (transportCost a M) T Y F) t) ((stateRate η χ (transportCost a M) T Y Y' F F') t) ≤ expense a M*η*((energy a η χ M T Y F) t+η^30) := by
  have he := p.small.1
  have hh : 0 ≤ (energy a η χ M T Y F) t := mass_nn p.reach.le _ _
  have hg := growth_pos p.valid p.pos
  have hk := tail_nn p.valid M
  unfold expense
  linarith only [p.work ht,mul_le_mul_of_nonneg_right p.range
    (show 0 ≤ tailCost a M*η^31 by positivity),
    show 0 ≤ growthCost a M*η^31 by positivity,
    show 0 ≤ tailCost a M*η*(energy a η χ M T Y F) t by positivity]

lemma begin_le : (energy a η χ M T Y F) 0+η^30 ≤ (8*M^4+1)*η^30 := by
  have h := pow_le_pow_of_le_one p.small.1.le p.small.2 (by decide : 30 ≤ 32)
  linarith only [p.initial,mul_le_mul_of_nonneg_right p.range
    (sq_nonneg (2*M*(M*η^16))), mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ M^4)]

lemma increase :
    (energy a η χ M T Y F) T ≤ budget a M*η^30 := by
  have he := p.small.1
  have ht := right_mem_Icc.mpr p.horizon.1
  apply (le_add_of_nonneg_right (by positivity : 0 ≤ η^30)).trans
  have h := LocalPDE.exponential (C := expense a M*η) zero_lt_one ht
    (p.continuous.add (continuousOn_const (c := η^30))) (fun t ht =>
      ⟨_,(p.energy_deriv ht).add_const _,by rw [one_mul]; exact p.rate ht⟩)
  apply h.trans
  rw [budget,mul_assoc (Real.exp _)]
  apply mul_le_mul _ p.begin_le _ (Real.exp_pos _).le
  · rw [Real.exp_le_exp,sub_zero,div_one,mul_assoc]
    exact mul_le_of_le_one_right (expense_pos p.valid p.pos).le
      (by rw [mul_comm]; exact (le_div_iff₀ he).mp p.horizon.2)
  exact add_nonneg (mass_nn p.reach.le _ _) (by positivity)

end Trial

end Stability
end DelayedHopf
