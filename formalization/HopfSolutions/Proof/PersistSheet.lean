module

public import HopfSolutions.Proof.PersistSlice

/-! Radial accuracy on every short real slice within the retained neighborhood. -/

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

lemma width_le (he : η ∈ Ioc 0 1) : (Fast.width η) ≤ η := by
  apply (Real.rpow_le_rpow_of_exponent_ge he.1 he.2 (show (1:ℝ) ≤ 5/4 by norm_num)).trans
  exact (Real.rpow_one _).le

def roundCost (A : ℝ) := (2*A+A)*A+radial A

lemma roundCost_pos (hA : 0 < A) : 0 < roundCost A := by
  unfold roundCost radial
  positivity

structure Sheet (a : Data) (η : ℝ) (u : Trajectory) (X : Space) (s A : ℝ)
    (f : ℂ → ℂ) : Prop extends Seed a η u X s A f where
  real : ∀ z : ℝ, |z| ≤ (Fast.width η)/4 → |‖f z‖^2-(plateau a η)| ≤ roundCost A*(η^(3/2:ℝ))

lemma sheet (he : η ∈ Ioc 0 1) (hA : 0 < A)
    (hh : ∀ y : ℝ, |y-x| ≤ η/2 → ∃ f, Seed a η u y s A f) (hy : |y-x| ≤ η/4) :
    ∃ f, Sheet a η u y s A f := by
  have hη := he.1
  obtain ⟨f,hf⟩ := hh y (by linarith)
  refine ⟨f,hf,fun z hz => ?_⟩
  have hz' : |y+z-x| ≤ η/2 := by
    rw [show y+z-x=y-x+z by ring]
    exact (abs_add_le ..).trans (by linarith only [hy,hz,width_le he])
  obtain ⟨g,hg⟩ := hh _ hz'
  have hu := hg.real he hA.le
  have h₁ : ‖f z‖ ≤ A := hf.size _ (by
    rw [Complex.norm_real,Real.norm_eq_abs]; linarith only [hz,abs_nonneg z])
  have h₂ := hf.trace _ hz
  rw [← AddCircle.coe_add] at h₂
  have h₃ : ‖u s (↑(y+z))‖+‖f z‖ ≤ 2*A+A := by
    linarith only [norm_le_norm_sub_add (u s (↑(y+z))) (f z),h₁,h₂,
      mul_le_of_le_one_right hA.le (pow_le_one₀ hη.le he.2 (n := 20))]
  apply (abs_sub_le _ (‖u s (↑(y+z))‖^2) _).trans
  rw [roundCost,add_mul,mul_assoc,abs_sub_comm (‖f z‖^2)]
  exact add_le_add ((Saturate.power_diff ..).trans (mul_le_mul h₃
    (h₂.trans (mul_le_mul_of_nonneg_left (deep he) hA.le)) (norm_nonneg _) (by positivity))) hu

end Persist
end DelayedHopf
