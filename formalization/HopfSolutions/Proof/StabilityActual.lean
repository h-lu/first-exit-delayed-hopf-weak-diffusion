module

public import HopfSolutions.Proof.StabilityPointwise

/-! The actual mild trajectory as a fast-time path on any of the chosen spatial intervals. -/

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

def actual (η : ℝ) (u : Trajectory) (X : Space) (s t : ℝ) :=
  LocalPDE.lift X u (era η s t)

def actualRate (η : ℝ) (u : Trajectory) (X : Space) (s t z : ℝ) :=
  eps η • LocalPDE.lift X (deriv u) (era η s t) z

lemma era_deriv (η s t) : HasDerivAt (era η s) (eps η) t := by
  simpa only [mul_one] using! (((hasDerivAt_id' t).const_mul (eps η)).const_add s)

lemma actual_path (p : (Ground a η χ u x s A K D H)) (X : Space) : LocalPDE.Path 0 (1/η) (Picard.reach η) D (actual η u X s) (actualRate η u X s) := by
  have h := p.sol.path (l := -a.T) (h := a.p+1) Subset.rfl X (Picard.reach η)
  obtain ⟨C,hC⟩ := h.finite
  have hm : MapsTo (era η s) (life η) (Icc (-a.T) (a.p+1)) :=
    fun t ht => mem_Icc_of_Ioo (p.time t ht)
  refine ⟨fun _ ht => h.space _ (hm ht),fun z hz => (h.time _ hz).comp
    (show Continuous (era η s) from ?_).continuousOn hm,
    fun _ ht => h.smooth _ (p.time _ (mem_Icc_of_Ioo ht)),
    fun _ ht => (h.slope _ (p.time _ (mem_Icc_of_Ioo ht))).const_smul (eps η),
    fun t ht z hz => ?_,fun _ ht _ hz => h.bound _ (hm ht) _ hz,
    ‖eps η‖*C,fun t ht z hz => ?_⟩
  · exact continuous_iff_continuousAt.mpr fun _ => (era_deriv ..).continuousAt
  · exact (h.deriv _ (p.time _ (mem_Icc_of_Ioo ht)) _ hz).scomp t (era_deriv η s t)
  rw [actualRate,norm_smul]
  exact mul_le_mul_of_nonneg_left (hC _ (p.time _ (mem_Icc_of_Ioo ht)) _ hz) (norm_nonneg _)

end Stability
end DelayedHopf
