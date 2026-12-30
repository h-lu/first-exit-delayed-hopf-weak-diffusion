module

public import HopfSolutions.Proof.Projection

/-! Projection of the original nonlinear PDE and variation of constants on the closed window. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf


variable {a : Data} {η : ℝ} {b : ℂ} {u : Trajectory}

def phase (a : Data) (η : ℝ) (j : ℤ) (s : ℝ) : ℂ :=
  ((s : ℂ) - zeta a η j) ^ 2 / (2 * eps η)

lemma phase_deriv (a : Data) (η : ℝ) (j : ℤ) (s : ℝ) :
    HasDerivAt (phase a η j) (((s : ℂ) - zeta a η j) / eps η) s := by
  unfold phase
  convert ((((hasDerivAt_id' s).ofReal_comp.sub_const (zeta a η j)).pow 2).div_const
    (2 * (eps η : ℂ))) using 1
  push_cast
  ring

lemma kernel_eq (a : Data) (η : ℝ) (j : ℤ) (s r : ℝ) :
    kernel a η j s r = Complex.exp (phase a η j s - phase a η j r) := by
  rw [kernel, sub_div]
  rfl

@[simp] lemma kernel_self (a : Data) (η : ℝ) (j : ℤ) (s : ℝ) : kernel a η j s s = 1 := by
  simp [kernel_eq]

lemma kernel_right (a : Data) (η : ℝ) (j : ℤ) (s r : ℝ) :
    HasDerivAt (kernel a η j s)
      (kernel a η j s r * (-((r : ℂ) - zeta a η j) / eps η)) r := by
  simp_rw [funext (kernel_eq a η j s), neg_div]
  exact ((phase_deriv a η j r).const_sub _).cexp

lemma drive_cont (hu : ContinuousOn u a.window) (η : ℝ) (b : ℂ) (s : ℝ) (j : ℤ) :
    ContinuousOn (drive a η b u j s) a.window := by
  have hc : Continuous (kernel a η j s) :=
    continuous_iff_continuousAt.mpr fun r => (kernel_right a η j s r).continuousAt
  have hd : ContinuousOn (fun r => coeff j (cubicProfile (u r))) a.window :=
    (coeff j).continuous.comp_continuousOn (cubicProfile_cont.comp_continuousOn hu)
  exact (hc.continuousOn.mul ((continuousOn_const.mul hd).add continuousOn_const)).div_const _

lemma drive_integrable (hu : ContinuousOn u a.window) (η : ℝ) (b : ℂ)
    {s : ℝ} (hs : s ∈ a.window) (j : ℤ) :
    IntervalIntegrable (drive a η b u j s) volume (-a.T) s := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hs.1]
  exact (drive_cont hu η b s j).mono (Icc_subset_Icc_right hs.2)

/-- The physical PDE gives an ODE for every spatial coefficient. There is
no truncation of the Fourier input to the cubic term. -/
lemma project_pde (ha : a.Valid) {s : ℝ} (u v : Profile)
    (hu : ContDiff ℝ 2 (fun x : ℝ => u x))
    (he : ∀ x : ℝ, (eps η : ℂ) * v x =
        (s - Complex.I) * u x +
        eps η * (a.R - Complex.I * a.D) * iteratedDeriv 2 (fun y : ℝ => u y) x +
        b * (‖u x‖ ^ 2 : ℝ) * u x + η ^ 2 * forcing a x) (j : ℤ) :
    eps η * coeff j v = (s - zeta a η j) * coeff j u +
      (b * coeff j (cubicProfile u) + η ^ 2 * (fhat a j : ℂ)) := by
  let w : ℝ → ℂ := fun x => u x
  have hc : Continuous w := hu.continuous
  have hd : Continuous (iteratedDeriv 2 w) := hu.continuous_iteratedDeriv 2 (by norm_num)
  have he' : (fun x : ℝ => (eps η : ℂ) * v x) =
      fun x => (s - Complex.I) * w x +
        eps η * (a.R - Complex.I * a.D) * iteratedDeriv 2 w x +
        b * (cubicProfile u) x + (η : ℂ) ^ 2 * forcing a x := by
    ext1 x
    rw [he]
    simp only [w, cubicProfile, ContinuousMap.coe_mk, Complex.real_smul, mul_assoc]
  have hq := congrArg (periodCoeff j) he'
  have hi : Continuous (fun x : ℝ => cubicProfile u x) :=
    (cubicProfile u).continuous.comp (AddCircle.continuous_mk' _)
  have hf : Continuous (fun x : ℝ => forcing a x) :=
    (forcing_cont ha).comp (AddCircle.continuous_mk' _)
  rw [periodCoeff_mul, periodCoeff_add j, periodCoeff_add j, periodCoeff_add j,
    periodCoeff_mul, periodCoeff_mul, periodCoeff_mul, periodCoeff_mul] at hq
  · dsimp only [w] at hq
    rw [coeff_second u j hu, periodCoeff_eq, periodCoeff_eq, periodCoeff_eq, periodCoeff_eq,
      forcing_coeff ha] at hq
    simp only [coeff_apply]
    rw [hq, linear_exponent ha]
    ring
  all_goals fun_prop

/-- One direction of the solution correspondence, valid also for a general
complex cubic coefficient. Continuity supplies both boundary traces. -/
theorem Physical.toMild (hu : Physical a η b u) (ha : a.Valid) (hη : 0 < η) :
    Mild a η b u := by
  refine ⟨hu.1, hu.2.1, fun s hs j => ?_⟩
  have hi := drive_integrable hu.1 η b hs j
  refine ⟨hi, ?_⟩
  let G := fun r => kernel a η j s r * coeff j (u r)
  have hG : ContinuousOn G (Icc (-a.T) s) :=
    (show Continuous (kernel a η j s) from
      continuous_iff_continuousAt.mpr fun r => (kernel_right _ _ _ s r).continuousAt).continuousOn.mul
        ((coeff j).continuous.comp_continuousOn (hu.1.mono (Icc_subset_Icc_right hs.2)))
  have hg : ∀ r ∈ Ioo (-a.T) s, HasDerivAt G (drive a η b u j s r) r := by
    intro r hr
    obtain ⟨hc,v,hv,he⟩ := hu.2.2 r ⟨hr.1,hr.2.trans_le hs.2⟩
    have hODE := project_pde ha (u r) v hc he j
    have e : (eps η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (eps_pos hη).ne'
    have hv' : HasDerivAt (fun x => coeff j (u x)) (coeff j v) r :=
      ((coeff j).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r hv
    convert (kernel_right a η j s r).mul hv' using 1
    change kernel a η j s r * (b * coeff j (cubicProfile (u r)) +
      ((η ^ 2 * fhat a j : ℝ) : ℂ)) / (eps η : ℂ) = _
    push_cast
    field_simp
    linear_combination -(kernel a η j s r) * hODE
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hG hg hi
  simpa [G, hu.2.1, coeff_apply, fourierCoeff] using h.symm

end DelayedHopf
