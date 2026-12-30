module

public import HopfSolutions.Proof.PersistReflection

/-! The radial defect retains its full order on a smaller complex disk. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Persist

open Logistic
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X Y : Space} {u : Trajectory} {d m n : ℕ} {V : Variations} {J : Covers}
variable {P h ε δ C H h₀ h₁ g₀ C₀ C₁ C₅ K₀ K₁ M₀ M₁ D₀ ρ₀ : ℝ}
variable {U : ℝ → Jet} {S : Finset ℤ} {ζ ξ : ℂ} {f g : ℂ → ℂ}

def radius (η : ℝ) := (η^(21/16:ℝ))

lemma radius_pos (he : 0 < η) : 0 < radius η := Real.rpow_pos_of_pos he _

lemma radius_ratio (he : 0 < η) : radius η / (Fast.width η) = η^(1/16:ℝ) := by
  change η^(21/16:ℝ) / η^(5/4:ℝ) = _
  rw [← Real.rpow_sub he]
  norm_num

lemma shrink : ∀ᶠ η in 𝓝[>] (0:ℝ), 24*radius η ≤ (Fast.width η)/4 := by
  filter_upwards [eta_small,(scale_mul (by norm_num : (0:ℝ) < 1/16) 24).eventually_le_const
    (by norm_num : (0:ℝ) < 1/4)] with η he hh
  rw [← radius_ratio he.1,← mul_div_assoc,div_le_iff₀ (Fast.width_pos he.1)] at hh
  linarith only [hh]

def diskCost (A : ℝ) := 101^24*(roundCost A+(2+A*A))

lemma diskCost_pos (hA : 0 < A) : 0 < diskCost A := by
  have := roundCost_pos hA
  unfold diskCost
  positivity

lemma Sheet.radial (h : Sheet a η u X s A f) (he : 0 < η) (hA : 0 < A)
    (hP : (plateau a η) ∈ Ioc 0 2) (hs : 24*radius η ≤ (Fast.width η)/4) (hz : ‖ζ‖ ≤ radius η) :
    ‖flaw (plateau a η) f ζ‖ ≤ diskCost A*(η^(3/2:ℝ)) := by
  have hh := roundCost_pos hA
  apply (interpolate_real (radius_pos he) hs (h.disk hP) (by positivity) (by positivity)
    (fun _ hx => h.slice hx) hz).trans_eq
  rw [radius_ratio he,← Real.rpow_mul_natCast he.le,
    show (1/16:ℝ)*(24:ℕ) = 3/2 by norm_num,← add_mul,← mul_assoc]
  rfl

end Persist
end DelayedHopf
