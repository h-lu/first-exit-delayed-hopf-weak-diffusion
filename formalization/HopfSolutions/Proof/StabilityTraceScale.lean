module

public import HopfSolutions.Proof.StabilityTraceBound

/-! Choosing one small-parameter range for the terminal trace estimate. -/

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

structure TraceScale (a : Data) (M H η : ℝ) : Prop where
  narrow : core η ≤ (Picard.reach η)
  localRange : core η ≤ period
  edge : decay (span η) (Picard.reach η) ≤ minimum
  mass : traceCost M*budget a M*η^14 ≤ 1
  price : 4*(2+M^2+H)*η^2 ≤ 1
  initial : M*η^14 ≤ 1

lemma reduce (A : ℝ) {n : ℕ} (hn : 0 < n) (hv : 0 < v) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), A*η^n ≤ v := by
  have hh : Tendsto (fun η : ℝ => A*η^n) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_pow hn.ne'] using (eta_tendsto.pow n).const_mul A
  exact hh.eventually_le_const hv

lemma trace_scale (a M H) : ∀ᶠ η in 𝓝[>] (0:ℝ), TraceScale a M H η := by
  filter_upwards [core_small,edge 1,eta_tendsto.eventually_le_const minimum_pos,
    reduce (traceCost M*budget a M) (by decide : 0 < 14) zero_lt_one,
    reduce (4*(2+M^2+H)) (by decide : 0 < 2) zero_lt_one,
    reduce M (by decide : 0 < 14) zero_lt_one] with η he hh h₁ h₂ h₃ h₄
  rw [pow_one] at hh
  exact ⟨he.1,he.2,hh.trans h₁,h₂,h₃,h₄⟩

lemma Trial.target (p : (Trial a η χ M T Y Y' F F')) (h : TraceScale a M H η) :
    LocalPDE.mass (η^2) (core η) (F T) ≤ (η^8)^2 := by
  apply (p.mass_bound h.narrow h.edge).trans
  apply (mul_le_mul_of_nonneg_left p.increase (traceCost_nn _)).trans
  rw [← mul_assoc,show 30=14+16 by rfl,pow_add,← mul_assoc,← pow_mul]
  exact mul_le_of_le_one_left (by positivity) h.mass

end Stability
end DelayedHopf
