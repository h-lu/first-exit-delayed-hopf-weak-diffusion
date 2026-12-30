module

public import HopfSolutions.Proof.StabilityState

/-! An admissible energy path obtained by applying the moving weight to two given paths. -/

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

lemma state_path (hc : |χ| ≤ 1) (hY : LocalPDE.Path 0 (1/η) (Picard.reach η) B Y Y')
    (hF : LocalPDE.Path 0 (1/η) (Picard.reach η) M F F') (c T) :
    LocalPDE.Path 0 (1/η) (Picard.reach η) (2*B*M) (state η χ c T Y F) (stateRate η χ c T Y Y' F F') := by
  obtain ⟨A,hA⟩ := hY.finite
  obtain ⟨C,hC⟩ := hF.finite
  refine ⟨fun t ht => (front_smooth η c T t).continuous.smul
    (chart_cont χ (hY.space t ht) (hF.space t ht)),fun z hz => ?_,
    fun _ ht => state_space (hY.smooth _ ht) (hF.smooth _ ht) η χ c T,
    fun _ ht => stateRate_cont (hY.space _ (mem_Icc_of_Ioo ht)) (hY.slope _ ht)
      (hF.space _ (mem_Icc_of_Ioo ht)) (hF.slope _ ht) η χ c T,
    fun _ ht _ hz => state_time (hY.deriv _ ht _ hz) (hF.deriv _ ht _ hz) η χ c T,
    fun _ ht _ hz => state_le hc (hY.bound _ ht _ hz) (hF.bound _ ht _ hz) η c T,
    |c| * (2*B*M)+(2*A*M+2*B*C),fun _ ht _ hz =>
      stateRate_le hc (hY.bound _ (mem_Icc_of_Ioo ht) _ hz) (hA _ ht _ hz)
        (hF.bound _ (mem_Icc_of_Ioo ht) _ hz) (hC _ ht _ hz) η c T⟩
  exact (front_cont ..).continuousOn.smul ((shear_cont χ).comp_continuousOn
    ((hY.time _ hz).star.mul (hF.time _ hz)))

lemma density_eq (η χ c T Y F t z) :
    density (span η) (Picard.reach η) (state η χ c T Y F t) z =
      (weight η c T t z)^2*‖coord χ (Y t z) (F t z)‖^2 := by
  rw [LocalPDE.density,state,norm_smul,Real.norm_of_nonneg (front_pos ..).le,weight,ψ]
  ring

end Stability
end DelayedHopf
