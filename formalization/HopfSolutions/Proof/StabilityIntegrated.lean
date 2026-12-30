module

public import HopfSolutions.Proof.StabilityTrial

/-! Integral production bound and initial mass for one local comparison. -/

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

namespace Trial
variable (p : (Trial a η χ M T Y Y' F F'))
include p

lemma work (ht : t ∈ Ioo 0 T) :
    LocalPDE.work (span η) (Picard.reach η) ((state η χ (transportCost a M) T Y F) t) ((stateRate η χ (transportCost a M) T Y Y' F F') t) ≤
      growthCost a M*η*(energy a η χ M T Y F) t+2*(Picard.reach η)*(tailCost a M*η^31) := by
  have h := p.inside ht
  have hr := p.reach
  have hY := p.reference.smooth t h
  have hF := p.difference.smooth t h
  have hW := p.path.space t (mem_Icc_of_Ioo h)
  have hd := (density_cont hW (span η) (Picard.reach η)).intervalIntegrable (μ := volume) (-(Picard.reach η)) (Picard.reach η)
  have hw := (motion_cont hW (p.path.slope _ h) (span η) (Picard.reach η)).intervalIntegrable (μ := volume) (-(Picard.reach η)) (Picard.reach η)
  have hf := (divergence_cont hY hF a η χ (transportCost a M) T t).intervalIntegrable (μ := volume) (-(Picard.reach η)) (Picard.reach η)
  have hh := intervalIntegral.integral_mono_on (neg_le_self hr.le)
    (hw.sub hf) ((hd.const_mul (growthCost a M*η)).add
      (intervalIntegrable_const (c := tailCost a M*η^31))) (fun z hz => by
        obtain ⟨s,e,he,hp,hq⟩ := p.localData _ (mem_Icc_of_Ioo ht) z hz
        exact local_bound rfl (he ht) hp p.edge hz hq)
  rw [intervalIntegral.integral_sub hw hf,flux_integral p.small.1 hY hF,sub_zero,
    intervalIntegral.integral_add (hd.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,
    smul_eq_mul,show (Picard.reach η) - -(Picard.reach η) = 2*(Picard.reach η) by ring] at hh
  exact hh

lemma initial :
    (energy a η χ M T Y F) 0 ≤ 2*(Picard.reach η)*(2*M*(M*η^16))^2 := by
  have ht : (0:ℝ) ∈ (life η) := left_mem_Icc.mpr (p.horizon.1.trans p.horizon.2)
  exact mass_le p.reach.le (p.path.space 0 ht)
    (fun z hz => state_le p.phase (p.reference.bound _ ht _ hz) (p.start _ hz) η (transportCost a M) T)
    (span η)

end Trial

end Stability
end DelayedHopf
