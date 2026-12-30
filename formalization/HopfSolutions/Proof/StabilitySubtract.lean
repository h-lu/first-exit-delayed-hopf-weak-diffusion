module

public import HopfSolutions.Proof.StabilityActual

/-! The equation for the difference of the actual and approximate trajectories. -/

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

lemma actual_rate (p : (Ground a η χ u x s A K D H)) (ht : t ∈ (life η)) (X z) :
    (actualRate η u X s) t z = Picard.rhs a η χ X (era η s t) ((actual η u X s) t) z := by
  rw [actualRate,Complex.real_smul,Picard.rhs,lap_eq]
  exact p.sol.equation (p.time t ht) X z

lemma subtract (hu : ContDiff ℝ 2 (U t)) (hv : ContDiff ℝ 2 (Y t))
    (he : U' t z = Picard.rhs a η χ X v (U t) z) (Y' : ℝ → ℝ → ℂ) :
    equation a η χ v (Y t z) ((U-Y) t) z ((U'-Y') t z)
      ((Y' t z)-Picard.rhs a η χ X v (Y t) z) := by
  have hl : lap (η^2) (U t-Y t) z = lap (η^2) (U t) z-lap (η^2) (Y t) z := by
    have hh : iteratedDeriv 2 (U t-Y t) z =
        iteratedDeriv 2 (U t) z-iteratedDeriv 2 (Y t) z :=
      iteratedDeriv_sub (n := 2) (by simpa using hu.contDiffAt (x := z))
        (by simpa using hv.contDiffAt (x := z))
    rw [lap,lap,lap,hh,smul_sub]
  simp only [equation,Pi.sub_apply,he,Picard.rhs,hl,difference,add_sub_cancel]
  ring

lemma actual_start (η u X s z) : (actual η u X s) 0 z = u s (X+(z:Space)) := by
  simp [actual,LocalPDE.lift,era]

lemma enlarge (h : LocalPDE.Path 0 (1/η) (Picard.reach η) B Y Y') (hm : B ≤ M) :
    LocalPDE.Path 0 (1/η) (Picard.reach η) M Y Y' :=
  ⟨h.space,h.time,h.smooth,h.slope,h.deriv,fun _ ht _ hz => (h.bound _ ht _ hz).trans hm,
    h.finite⟩

end Stability
end DelayedHopf
