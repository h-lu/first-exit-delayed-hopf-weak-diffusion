module

public import HopfSolutions.Proof.PersistLasting

/-! Divided differences scaled to the smaller of two concentric disks. -/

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

open Metric

def divided (f : ℂ → ℂ) (r : ℝ) (ζ z : ℂ) := (r:ℂ)*dslope f ζ z

lemma slope_eq (f : ℂ → ℂ) (ζ ξ : ℂ) :
    ‖ξ-ζ‖ * ‖dslope f ζ ξ‖ = ‖f ξ-f ζ‖ := by
  rw [← norm_mul,← smul_eq_mul,sub_smul_dslope]

lemma divided_norm (hr : 0 ≤ r) (f ζ ξ) :
    ‖divided f r ζ ξ‖ = r*‖dslope f ζ ξ‖ := by
  rw [divided,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr]

lemma divided_small (hr : 0 ≤ r) (hd : r ≤ ‖ξ-ζ‖) (h₀ : ‖f ζ‖ ≤ A) (h₁ : ‖f ξ‖ ≤ A) :
    ‖divided f r ζ ξ‖ ≤ 2*A := by
  rw [divided_norm hr,two_mul]
  apply (mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans
  rw [slope_eq]
  exact (norm_sub_le ..).trans (add_le_add h₁ h₀)

lemma divided_disk (hf : Factor.Bound f 0 R B) (hR : 0 < R) (hr : 0 ≤ r)
    (hz : ‖ζ‖ ≤ R/2) :
    Factor.Bound (divided f r ζ) 0 R (4*B*(r/R)) := by
  apply Factor.maximum (analyticOnNhd_const.mul (hf.an.dslope ζ)) hR
  intro ξ hξ
  have he : ‖ξ‖ = R := by simpa using mem_sphere.mp hξ
  have h₁ : R/2 ≤ ‖ξ-ζ‖ := by linarith only [norm_le_norm_sub_add ξ ζ,he,hz]
  have h₂ := hf.le ζ (mem_closedBall.mpr (by rw [dist_zero_right]; linarith))
  have h₃ := hf.le ξ (sphere_subset_closedBall hξ)
  have h₄ := divided_small (half_pos hR).le h₁ h₂ h₃
  rw [divided_norm (half_pos hR).le] at h₄
  change ‖divided f r ζ ξ‖ ≤ _
  rw [divided_norm hr]
  calc
    _ = r/(R/2)*(R/2 * ‖dslope f ζ ξ‖) := by field_simp
    _ ≤ r/(R/2)*(2*B) := mul_le_mul_of_nonneg_left h₄ (by positivity)
    _ = _ := by field_simp; ring

end Persist
end DelayedHopf
