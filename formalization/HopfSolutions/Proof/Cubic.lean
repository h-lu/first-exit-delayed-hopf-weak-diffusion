module

public import HopfSolutions.Proof.Singularity
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! Removing the cubic zero of sinh z − z and the simple zero of sinh z. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Hyperbolic

def unit3 (z : ℂ) := if z = 0 then 1 else 6 * f z / z^3

@[simp] lemma unit3_zero : unit3 0 = 1 := by simp [unit3]

lemma f_eq (z : ℂ) : f z = z^3 / 6 * unit3 z := by
  by_cases hz : z = 0
  · simp [hz,f]
  rw [unit3,ite_eq_right hz]
  field_simp

lemma unit3_analytic : AnalyticAt ℂ unit3 0 := by
  obtain ⟨F,hF,he⟩ := (Complex.analyticAt_sinh (x := 0)).exists_eq_sum_add_pow_mul 4
  have ha : AnalyticAt ℂ (fun z => 1 + 6 * z * F z) 0 := by fun_prop
  suffices unit3 = fun z => 1 + 6 * z * F z from this.symm ▸ ha
  funext z
  by_cases h : z = 0
  · simp [h]
  have hl := he z
  norm_num [Finset.sum_range_succ,iteratedDeriv_succ',Complex.deriv_sinh,Complex.deriv_cosh,
    Nat.factorial] at hl
  rw [unit3,ite_eq_right h,f,hl]
  field_simp
  ring

def unit1 (z : ℂ) := 1 + z^2 / 6 * unit3 z
@[simp] lemma unit1_zero : unit1 0 = 1 := by simp [unit1]

lemma sinh_eq (z : ℂ) : Complex.sinh z = z * unit1 z := by
  unfold unit1
  have h := f_eq z
  unfold f at h
  linear_combination h

lemma unit1_analytic : AnalyticAt ℂ unit1 0 := by
  have h := unit3_analytic
  unfold unit1
  fun_prop

def ratioAt (i : Side) (z : ℂ) :=
  Complex.exp (dir i * (z/2)) * unit3 z / unit1 (z/2)^3

@[simp] lemma ratioAt_zero (i : Side) : ratioAt i 0 = 1 := by simp [ratioAt]

lemma ratioAt_diff (i : Side) : DifferentiableAt ℂ (ratioAt i) 0 := by
  have h : DifferentiableAt ℂ (fun z => unit1 (z/2)) 0 :=
    DifferentiableAt.comp (g := unit1) (f := fun z : ℂ => z/2) 0
      (by simpa using unit1_analytic.differentiableAt) (by fun_prop)
  have he : DifferentiableAt ℂ (fun z => Complex.exp (dir i * (z/2))) 0 := by fun_prop
  exact (he.mul unit3_analytic.differentiableAt).div (h.pow 3) (by simp)

lemma local_bound {g : ℂ → ℂ} (hd : DifferentiableAt ℂ g 0) (hg : g 0 = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ z in 𝓝 (0:ℂ), ‖g z‖ ≤ K * ‖z‖ := by
  obtain ⟨K,hK,h⟩ := hd.isBigO_sub.exists_pos
  exact ⟨K,hK,by simpa [hg] using h.bound⟩

lemma log_bound (i : Side) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ z in 𝓝 (0:ℂ), ‖Complex.log (ratioAt i z)‖ ≤ K * ‖z‖ := by
  exact local_bound (g := fun z => Complex.log (ratioAt i z))
    ((ratioAt_diff i).clog (by simp [Complex.one_mem_slitPlane])) (by simp)

end Hyperbolic
end DelayedHopf
