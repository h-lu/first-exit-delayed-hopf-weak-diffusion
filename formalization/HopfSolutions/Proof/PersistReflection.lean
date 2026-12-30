module

public import HopfSolutions.Proof.PersistInterpolate

/-! The holomorphic reflection and the radial defect of the initial polynomial. -/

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

def mirror (f : ℂ → ℂ) (z : ℂ) := conj (f (conj z))

lemma mirror_real (f : ℂ → ℂ) (x : ℝ) : mirror f x = conj (f x) := by simp [mirror]

lemma mirror_norm (f : ℂ → ℂ) (ζ : ℂ) : ‖mirror f ζ‖ = ‖f (conj ζ)‖ := by simp [mirror]

def flaw (P : ℝ) (f : ℂ → ℂ) (z : ℂ) := P-f z*mirror f z

lemma flaw_real (P : ℝ) (f : ℂ → ℂ) (x : ℝ) : flaw P f x = ((P-‖f x‖^2:ℝ):ℂ) := by
  rw [flaw,mirror_real,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_sub]

lemma Sheet.disk (h : Sheet a η u X s A f) (hP : (plateau a η) ∈ Ioc 0 2) :
    Factor.Bound (flaw (plateau a η) f) 0 (Fast.width η) (2+A*A) := by
  constructor
  · intro z _
    exact analyticAt_const.sub ((h.entire.analyticAt z).mul
      (Modulated.reflected_an (h.entire.analyticAt (conj z))))
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right] at hz
  apply (norm_sub_le ..).trans
  rw [norm_mul,mirror_norm,Complex.norm_real,Real.norm_of_nonneg hP.1.le]
  exact add_le_add hP.2 (mul_le_mul (h.size z hz) (h.size _ (by simpa using hz : ‖conj z‖ ≤ (Fast.width η)))
    (norm_nonneg _) ((norm_nonneg _).trans (h.size z hz)))

lemma Sheet.slice (h : Sheet a η u X s A f) (hx : |x| ≤ (Fast.width η)/4) :
    ‖flaw (plateau a η) f x‖ ≤ roundCost A*(η^(3/2:ℝ)) := by
  rw [flaw_real,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
  exact h.real x hx

end Persist
end DelayedHopf
