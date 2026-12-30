module

public import HopfSolutions.Proof.StabilityGuard

/-! A strict improvement at every point of the closed moving interval. -/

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

lemma sq_power (he : η ∈ Ioc 0 1) : η^2 ≤ (η^(3/2:ℝ)) := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge he.1 he.2 (by norm_num)

lemma sq_sqrt (he : η ∈ Ioc 0 1) : η^2 ≤ √η := by
  rw [Real.sqrt_eq_rpow,← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge he.1 he.2 (by norm_num)

namespace Context
variable (p : (Context a η χ u x s A K D H B M))
include p

lemma localize (ht : T ∈ Ico 0 (1/η)) (hy : |y-x| ≤ (region η (transportCost a M)) T) :
    ∃ Y Y', (Reference a η χ u (y:Space) s B Y Y') :=
  p.given y (hy.trans (region_le (transport_pos p.ground.valid M).le ht.1))

lemma improve (hg : Guard a η χ u x s B M T)
    (hT : T ∈ Ico 0 (1/η)) (hy : |y-x| ≤ (region η (transportCost a M)) T) :
    separation a η χ u s T y ≤ (2*B+1)*√η := by
  obtain ⟨Y,Y',hY⟩ := p.localize hT hy
  have h₀ : |(0:ℝ)| ≤ (Picard.reach η) := by rw [abs_zero]; exact (reach_pos p.ground.small.1).le
  have hh := hY.close p.ground.small p.constants.bp (mem_Icc_of_Ico hT) h₀
  rw [AddCircle.coe_zero,add_zero] at hh
  apply (norm_sub_le_norm_sub_add_norm_sub _ (Y T 0) _).trans
  exact (add_le_add ((p.at_center hY hg hT hy).trans (sq_sqrt p.ground.small)) hh).trans_eq
    (by ring)

lemma intensity (hg : Guard a η χ u x s B M T)
    (hT : T ∈ Ico 0 (1/η)) (hy : |y-x| ≤ (region η (transportCost a M)) T) :
    |‖u (era η s T) y‖^2-(plateau a η)| ≤ (D+2*B)*(η^(3/2:ℝ)) := by
  obtain ⟨Y,Y',hY⟩ := p.localize hT hy
  have hr := (reach_pos p.ground.small.1).le
  have ht := mem_Icc_of_Ico hT
  have h₁ := hY.path.bound T ht 0 ⟨neg_nonpos.mpr hr,hr⟩
  have h₂ := ((u (era η s T)).norm_coe_le_norm (y:Space)).trans
    (p.ground.sol.bounded _ (mem_Icc_of_Ioo (p.ground.time _ ht)))
  have h₃ := hY.square T ht 0 (by rwa [abs_zero])
  apply (abs_sub_le _ (‖Y T 0‖^2) _).trans
  exact (add_le_add ((Saturate.power_diff ..).trans (mul_le_mul (add_le_add h₂ h₁)
    ((p.at_center hY hg hT hy).trans (sq_power p.ground.small)) (norm_nonneg _)
    (add_nonneg ((norm_nonneg _).trans h₂) p.constants.bp.le))) h₃).trans_eq (by ring)

end Context

end Stability
end DelayedHopf
