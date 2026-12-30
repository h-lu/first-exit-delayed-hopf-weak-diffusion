module

public import HopfSolutions.Proof.StabilityContext

/-! Verifying every local coefficient and residual assumption for the two paths. -/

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

namespace Context
variable (p : (Context a η χ u x s A K D H B M))
include p

lemma paths (hY : (Reference a η χ u X s B Y Y')) :
    LocalPDE.Path 0 (1/η) (Picard.reach η) M Y Y' ∧ LocalPDE.Path 0 (1/η) (Picard.reach η) M ((actual η u X s)-Y) ((actualRate η u X s)-Y') :=
  ⟨enlarge hY.path p.constants.ref,
    enlarge ((actual_path p.ground X).sub hY.path) p.constants.bound⟩

lemma point (hY : (Reference a η χ u X s B Y Y')) (ht : t ∈ (life η)) (hz : z ∈ Icc (-(Picard.reach η)) (Picard.reach η)) :
    Point a η χ M (era η s t) (Y t z) (Y' t z) ((actual η u X s-Y) t z) (LocalPDE.grad (η^2) (Y t) z) (Y' t z-Picard.rhs a η χ X (era η s t) (Y t) z) := by
  have he := p.ground.small
  have hh := abs_le.mpr hz
  have k₀ := p.constants
  obtain ⟨h₁,h₂⟩ := p.paths hY
  exact ⟨p.ground.valid,he,p.ground.phase,k₀.large,h₁.bound _ ht _ hz,
    k₀.inverse he.1 p.scales.radial (hY.square _ ht _ hh),h₂.bound _ ht _ hz,
    p.gradient ht hh hY,p.drift ht,(hY.square _ ht _ hh).trans (k₀.power_le he),
    (hY.speed _ ht _ hh).trans (k₀.power_le he),
    (hY.residual _ ht _ hh).trans (mul_le_mul_of_nonneg_right k₀.ref (pow_nonneg he.1.le 16))⟩

lemma matched (hY : (Reference a η χ u X s B Y Y')) (ht : t ∈ Ioo 0 (1/η)) (z) :
    equation a η χ (era η s t) (Y t z) (((actual η u X s)-Y) t) z (((actualRate η u X s)-Y') t z) (Y' t z-Picard.rhs a η χ X (era η s t) (Y t) z) :=
  subtract ((actual_path p.ground X).smooth _ ht) (hY.path.smooth _ ht)
    (actual_rate p.ground (mem_Icc_of_Ioo ht) X z) Y'

end Context


lemma Context.gradient_half (p : (Context a η χ u x s A K D H B M)) (hY : (Reference a η χ u X s B Y Y')) (ht : t ∈ Ioo 0 (1/η)) :
    half (η^2) (core η) (LocalPDE.grad (η^2) (((actual η u X s)-Y) t)) ≤ (2*H+4*M^2) := by
  have hr := (core_pos p.ground.small.1).le
  have hs := p.scales.trace.narrow
  have hw := (actual_path p.ground X).smooth t ht
  have hv := hY.path.smooth t ht
  have hu := p.ground.sol.local_grad X _ (p.ground.time t (mem_Icc_of_Ioo ht)) (core η)
    ⟨hr,p.scales.trace.localRange⟩
  have hb : ∀ z ∈ Icc (-(core η)) (core η), ‖LocalPDE.grad (η^2) (Y t) z‖ ≤ M := by
    intro z hz
    exact (p.gradient (mem_Icc_of_Ioo ht) ((abs_le.mpr hz).trans hs) hY).trans
      (mul_le_of_le_one_right p.constants.pos.le (Real.sqrt_le_one.mpr p.ground.small.2))
  have hh := half_bound hr hv hb
  apply (half_sub hr hw hv (η^2)).trans
  apply add_le_add (mul_le_mul_of_nonneg_left hu zero_le_two)
  linarith only [hh,mul_le_mul_of_nonneg_right (hs.trans p.scales.range) (sq_nonneg M)]

end Stability
end DelayedHopf
