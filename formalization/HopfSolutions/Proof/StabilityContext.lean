module

public import HopfSolutions.Proof.StabilityParameters

/-! The simultaneous small-parameter range for the forward comparison. -/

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

structure Scales (a : Data) (H B M η : ℝ) : Prop where
  trace : TraceScale a M (2*H+4*M^2) η
  range : (Picard.reach η) ≤ 1
  edge : decay (span η) (Picard.reach η) ≤ η^16
  radial : (B*η^(3/2:ℝ)) ≤ a.p/2

lemma scales (ha : a.Valid) (H B M) : ∀ᶠ η in 𝓝[>] (0:ℝ), Scales a H B M η := by
  filter_upwards [trace_scale a M (2*H+4*M^2),edge 16,eta_small,shrink,
    (Logistic.scale_mul (by norm_num : (0:ℝ) < 3/2) B).eventually_le_const (half_pos ha.p_pos)]
    with η ht hε he hs hm
  refine ⟨ht,?_,hε,hm⟩
  unfold Picard.reach
  linarith only [hs,(Persist.width_le (show η ∈ Ioc 0 1 from ⟨he.1,he.2.1⟩)).trans he.2.1]

structure Context (a : Data) (η χ : ℝ) (u : Trajectory) (x s A K D H B M : ℝ) : Prop where
  ground : (Ground a η χ u x s A K D H)
  constants : Constants a K D B M
  scales : Scales a H B M η
  given : Provided a η χ u x s B

namespace Context
variable (p : (Context a η χ u x s A K D H B M))
include p

lemma drift (ht : t ∈ (life η)) : |era η s t-(plateau a η)| ≤ M*η := by
  apply (p.ground.drift _ ht).trans
  have he := p.ground.small
  exact mul_le_mul p.constants.drift (by rw [sq]; exact mul_le_of_le_one_right he.1.le he.2)
    (sq_nonneg _) p.constants.pos.le

lemma gradient (ht : t ∈ (life η)) (hz : |z| ≤ (Picard.reach η)) (hY : (Reference a η χ u X s B Y Y')) :
    ‖(LocalPDE.grad (η^2) (Y t) z)‖ ≤ M*√η := by
  apply (hY.gradient _ ht _ hz).trans
  rw [Real.sqrt_eq_rpow]
  have he := p.ground.small
  exact mul_le_mul p.constants.ref
    (Real.rpow_le_rpow_of_exponent_ge he.1 he.2 (by norm_num)) (Real.rpow_nonneg he.1.le _)
    p.constants.pos.le

end Context

end Stability
end DelayedHopf
