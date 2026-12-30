module

public import HopfSolutions.Proof.StabilitySubtract

/-! Choosing the common constants before the speed of the comparison interval. -/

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

structure Constants (a : Data) (K D B M : ℝ) : Prop where
  valid : a.Valid
  size : 1 ≤ B
  drift : K ≤ M
  bound : D+B ≤ M
  limit : 4*B+2 ≤ M
  lower : (√(a.p/2))⁻¹ ≤ M

lemma constants (ha : a.Valid) (hB : 1 ≤ B) (K D) : ∃ M, Constants a K D B M := by
  obtain ⟨M,h₁,h₂,h₃,h₄⟩ := ((eventually_ge_atTop K).and ((eventually_ge_atTop (D+B)).and
    ((eventually_ge_atTop (4*B+2)).and (eventually_ge_atTop (√(a.p/2))⁻¹)))).exists
  exact ⟨M,ha,hB,h₁,h₂,h₃,h₄⟩

namespace Constants
variable (k₀ : Constants a K D B M)
include k₀

lemma ref : B ≤ M := by linarith only [k₀.limit,k₀.size]
lemma large : 1 ≤ M := k₀.size.trans k₀.ref
lemma pos : 0 < M := zero_lt_one.trans_le k₀.large
lemma bp : 0 < B := zero_lt_one.trans_le k₀.size

lemma inverse (he : 0 < η) (hh : B*η^(3/2:ℝ) ≤ a.p/2)
    (hv : |‖V‖^2-(plateau a η)| ≤ B*η^(3/2:ℝ)) : 1 ≤ M*‖V‖ := by
  have hp := Real.sqrt_pos.mpr (half_pos k₀.valid.p_pos)
  have hx : √(a.p/2) ≤ ‖V‖ := (Real.sqrt_le_iff).mpr
    ⟨norm_nonneg _,by linarith only [(abs_le.mp hv).1,hh,k₀.valid.plateau_gt he]⟩
  rw [← inv_mul_cancel₀ hp.ne']
  exact mul_le_mul k₀.lower hx hp.le k₀.pos.le

lemma power_le (he : η ∈ Ioc 0 1) :
    B*η^(3/2:ℝ) ≤ M*η := by
  have h₀ : η^(3/2:ℝ) ≤ η :=
    (Real.rpow_le_rpow_of_exponent_ge he.1 he.2 (by norm_num : (1:ℝ) ≤ 3/2)).trans
      (Real.rpow_one η).le
  exact mul_le_mul k₀.ref h₀ (Real.rpow_nonneg he.1.le _) k₀.pos.le

end Constants

end Stability
end DelayedHopf
