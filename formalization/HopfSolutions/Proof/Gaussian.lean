module

public import HopfSolutions.Proof.LinearMode
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! Whole-line Gaussian transform. The imaginary translation costs no extra factor. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf


variable {a : Data} {η : ℝ}

/-- No small-frequency restriction is needed in the whole-line identity. -/
theorem full_kernel (hη : 0 < η) (a : Data) (j : ℤ) (s : ℝ) :
    Integrable (kernel a η j s) ∧
    (∫ r : ℝ, kernel a η j s r) =
      ((Real.sqrt (2 * π) * η ^ 2 : ℝ) : ℂ) * Complex.exp (phase a η j s) := by
  let b := (-(1 / (2 * eps η)) : ℝ)
  let z := zeta a η j
  let c := -2 * (b : ℂ) * z
  let d := phase a η j s + (b : ℂ) * z ^ 2
  have he := eps_pos hη
  have hb : (b : ℂ).re < 0 := by
    rw [Complex.ofReal_re]
    exact neg_lt_zero.mpr (by positivity)
  have hb' : (b : ℂ) ≠ 0 := fun e => by rw [e, Complex.zero_re] at hb; exact lt_irrefl _ hb
  have hK : kernel a η j s = fun r : ℝ => Complex.exp (b * (r : ℂ) ^ 2 + c * r + d) := by
    ext1 r
    rw [kernel_eq]
    congr 1
    dsimp only [b, c, d, z, phase]
    push_cast
    ring
  rw [hK]
  refine ⟨integrable_cexp_quadratic' hb c d, ?_⟩
  rw [integral_cexp_quadratic hb]
  have ed : d - c ^ 2 / (4 * (b : ℂ)) = phase a η j s := by
    dsimp only [c, d]
    field_simp
    ring
  rw [ed]
  congr 1
  have hπ : (π : ℂ) / -(b : ℂ) = ((2 * π * eps η : ℝ) : ℂ) := by
    unfold b
    push_cast
    simp only [neg_neg, one_div, div_inv_eq_mul]
    ring
  have hr : Real.sqrt (2 * π * eps η) = Real.sqrt (2 * π) * η ^ 2 := by
    rw [Real.sqrt_mul (by positivity), eps, show η ^ 4 = (η ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg η)]
  rw [hπ, ← hr, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
  push_cast
  rfl

lemma full_limit (hη : 0 < η) (a : Data) (j : ℤ) (s : ℝ) :
    Tendsto (fun t : ℝ => ∫ r in (-t)..t, kernel a η j s r)
      atTop (𝓝 (((Real.sqrt (2 * π) * η ^ 2 : ℝ) : ℂ) * Complex.exp (phase a η j s))) := by
  obtain ⟨h, e⟩ := full_kernel hη a j s
  rw [← e]
  exact intervalIntegral_tendsto_integral h tendsto_neg_atTop_atBot tendsto_id

/-- Write a mode's complete Gaussian contribution in the normalization of (1.6). -/
lemma full_normalized (hη : 0 < η) (a : Data) (j : ℤ) (s : ℝ) :
    ((fhat a j / η ^ 2 : ℝ) : ℂ) *
      (((Real.sqrt (2 * π) * η ^ 2 : ℝ) : ℂ) * Complex.exp (phase a η j s)) =
      Real.sqrt η * incidentCoeff a η s j := by
  have hne : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
  unfold incidentCoeff
  rw [Real.sqrt_div (by positivity)]
  dsimp only [phase]
  push_cast
  have hrt : (Real.sqrt η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hη).ne'
  field_simp

end DelayedHopf
