module

public import HopfSolutions.Proof.StabilityCoreWeight

/-! Control of the terminal mass at the trace scale by the comparison energy. -/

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

def traceCost (M : ℝ) := (2*M/(minimum*insideMin))^2

lemma traceCost_nn (M) : 0 ≤ traceCost M := sq_nonneg _

namespace Trial
variable (p : (Trial a η χ M T Y Y' F F'))
include p

lemma density_bound (hr : core η ≤ (Picard.reach η)) (hε : decay (span η) (Picard.reach η) ≤ minimum)
    (hz : z ∈ Icc (-(core η)) (core η)) :
    LocalPDE.density (η^2) (core η) (F T) z ≤
      traceCost M*LocalPDE.density (span η) (Picard.reach η) ((state η χ (transportCost a M) T Y F) T) z := by
  have hh := Icc_subset_Icc (neg_le_neg hr) hr hz
  obtain ⟨_,_,_,hp,_⟩ := p.localData _ (right_mem_Icc.mpr p.horizon.1) _ hh
  have h₀ := mul_pos minimum_pos insideMin_pos
  have hm := p.pos
  have h : ‖F T z‖ ≤ (2*M/(minimum*insideMin))*
      (weight η (transportCost a M) T T z*‖coord χ (Y T z) (F T z)‖) := by
    apply hp.distance.trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [div_mul_eq_mul_div,le_div_iff₀ h₀]
    exact mul_le_mul_of_nonneg_left (weight_lower p.small hε (abs_le.mpr hz) _ _) (by positivity)
  rw [density_eq,traceCost,← mul_pow,← mul_pow]
  exact (LocalPDE.density_bound hz le_rfl _).trans (pow_le_pow_left₀ (norm_nonneg _) h 2)

lemma mass_bound (hr : core η ≤ (Picard.reach η)) (hε : decay (span η) (Picard.reach η) ≤ minimum) :
    LocalPDE.mass (η^2) (core η) (F T) ≤ traceCost M*(energy a η χ M T Y F) T := by
  have hp := (core_pos p.small.1).le
  have hc := density_cont (p.path.space _ p.horizon) (span η) (Picard.reach η)
  have hi := density_cont (p.difference.space _ p.horizon) (η^2) (core η)
  have hh := intervalIntegral.integral_mono_on (μ := volume) (neg_le_self hp)
    (hi.intervalIntegrable _ _) ((hc.intervalIntegrable _ _).const_mul (traceCost M))
    (fun _ hz => p.density_bound hr hε hz)
  rw [intervalIntegral.integral_const_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval
    (neg_le_neg hr) (neg_le_self hp) hr
    (Eventually.of_forall fun _ => by unfold LocalPDE.density; positivity)
    (hc.intervalIntegrable _ _)) (traceCost_nn _))

end Trial

end Stability
end DelayedHopf
