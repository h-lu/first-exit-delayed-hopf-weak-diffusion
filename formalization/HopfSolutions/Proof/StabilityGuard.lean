module

public import HopfSolutions.Proof.StabilityMatch

/-! A bootstrap condition relative to the actual initial field rotated at the plateau frequency. -/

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

def separation (a : Data) (η χ : ℝ) (u : Trajectory) (s t y : ℝ) :=
  ‖u (era η s t) y-turn χ (plateau a η) t*u s y‖

def Guard (a : Data) (η χ : ℝ) (u : Trajectory) (x s B M T : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ y : ℝ, |y-x| ≤ (region η (transportCost a M)) t → separation a η χ u s t y ≤ (2*B+2)*√η

lemma separation_zero (a η χ u s y) : separation a η χ u s 0 y = 0 := by
  simp [separation,era,turn_zero]

lemma Guard.restrict (h : Guard a η χ u x s B M T) (ht : t ≤ T) :
    Guard a η χ u x s B M t :=
  fun _ hr => h _ (Icc_subset_Icc_right ht hr)

lemma Context.zone (p : (Context a η χ u x s A K D H B M)) (hY : (Reference a η χ u (y:Space) s B Y Y')) (hg : Guard a η χ u x s B M T)
    (hT : T ∈ (life η)) (hy : |y-x| ≤ (region η (transportCost a M)) T) (ht : t ∈ Icc 0 T) (hz : |z| ≤ (Picard.reach η)) :
    ‖((actual η u (y:Space) s)-Y) t z‖ ≤ M*√η ∨ 1/2 ≤ leak η (transportCost a M) T t z := by
  rcases region_split p.ground.small.1 hy t z with hin|hout
  · left
    have hh := hg t ht _ hin
    have hv := hY.close p.ground.small p.constants.bp (Icc_subset_Icc_right hT.2 ht) hz
    rw [← AddCircle.coe_add] at hv
    have he : (actual η u (y:Space) s) t z = u (era η s t) (↑(y+z)) := by
      simp [actual,LocalPDE.lift]
    simp only [Pi.sub_apply,he]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (turn χ (plateau a η) t*u s (↑(y+z))) _).trans
    rw [norm_sub_rev _ (Y t z)]
    apply (add_le_add hh hv).trans
    linarith only [mul_le_mul_of_nonneg_right p.constants.limit (Real.sqrt_nonneg η)]
  exact Or.inr hout


lemma Context.trial (p : (Context a η χ u x s A K D H B M)) (hY : (Reference a η χ u (y:Space) s B Y Y')) (hg : Guard a η χ u x s B M T)
    (hT : T ∈ (life η)) (hy : |y-x| ≤ (region η (transportCost a M)) T) :
    Trial a η χ M T Y Y' ((actual η u (y:Space) s)-Y) ((actualRate η u (y:Space) s)-Y') := by
  obtain ⟨h₁,h₂⟩ := p.paths hY
  refine ⟨p.ground.valid,p.ground.small,Spin.angle_one p.ground.phase,p.constants.large,hT,
    p.scales.edge,p.scales.range,h₁,h₂,fun z hz => ?_,fun t ht z hz => ?_⟩
  · simp only [Pi.sub_apply,actual_start]
    exact (hY.initial _ (abs_le.mpr hz)).trans (mul_le_mul_of_nonneg_right p.constants.ref
      (pow_nonneg p.ground.small.1.le 16))
  exact ⟨era η s t,_,fun ht' => p.matched hY ⟨ht'.1,ht'.2.trans_le hT.2⟩ z,
    p.point hY (Icc_subset_Icc_right hT.2 ht) hz,p.zone hY hg hT hy ht (abs_le.mpr hz)⟩

lemma Context.at_center (p : (Context a η χ u x s A K D H B M)) (hY : (Reference a η χ u (y:Space) s B Y Y')) (hg : Guard a η χ u x s B M T)
    (hT : T ∈ Ico 0 (1/η)) (hy : |y-x| ≤ (region η (transportCost a M)) T) :
    ‖u (era η s T) y-Y T 0‖ ≤ η^2 := by
  have ht := (p.trial hY hg (mem_Icc_of_Ico hT) hy).point p.scales.trace hT.2
    (fun ht => p.gradient_half hY ⟨ht,hT.2⟩)
  simpa only [Pi.sub_apply,actual,LocalPDE.lift,AddCircle.coe_zero,add_zero] using ht

end Stability
end DelayedHopf
