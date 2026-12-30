module

public import HopfSolutions.Proof.StabilityTraceScale

/-! Center error from the local mass and a single gradient estimate. -/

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

lemma Trial.point (p : (Trial a η χ M T Y Y' F F')) (h : TraceScale a M H η) (hT : T < (1/η))
    (hg : 0 < T → half (η^2) (core η) (LocalPDE.grad (η^2) (F T)) ≤ H) :
    ‖F T 0‖ ≤ η^2 := by
  have he := p.small.1
  have hr := core_pos he
  rcases p.horizon.1.eq_or_lt with ht|ht
  · rw [← ht]
    apply (p.start _ ⟨neg_nonpos.mpr p.reach.le,p.reach.le⟩).trans
    rw [show (16:ℕ)=14+2 from rfl,pow_add,← mul_assoc]
    exact mul_le_of_le_one_left (sq_nonneg _) h.initial
  have hw := p.difference.smooth T ⟨ht,hT⟩
  have hb := fun z hz => p.difference.bound _ p.horizon z
    (Icc_subset_Icc (neg_le_neg h.narrow) h.narrow hz)
  have hh := LocalPDE.point (sq_pos_of_pos he) hr.le (core_decay he)
    hw hb (pow_pos he 8) (p.target h) (hg ht)
  have hm := mul_le_mul_of_nonneg_right (h.narrow.trans p.range) (sq_nonneg M)
  apply le_of_sq_le_sq _ (sq_nonneg _)
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos he)).mp
  apply hh.trans
  linarith only [mul_le_mul_of_nonneg_left hm (pow_pos he 8).le,
    mul_le_mul_of_nonneg_right h.price (pow_pos he 6).le]

end Stability
end DelayedHopf
