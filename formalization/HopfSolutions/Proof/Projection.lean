module

public import HopfSolutions.Proof.Source

/-! Fourier projection in the circle norm and integration by parts on a full period. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf


abbrev Profile := C(Space, ℂ)

lemma profile_integrable (u : Profile) : Integrable u AddCircle.haarAddCircle :=
  u.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- The frequency functional is bounded with norm at most one. -/
lemma coeff_le (u : Profile) (j : ℤ) : ‖fourierCoeff u j‖ ≤ ‖u‖ := by
  have e : ∀ᵐ x ∂AddCircle.haarAddCircle, ‖fourier (-j) x • u x‖ ≤ ‖u‖ :=
    Eventually.of_forall fun x => by simpa [norm_smul] using u.norm_coe_le_norm x
  simpa [fourierCoeff] using norm_integral_le_of_norm_le_const e

def coeff (j : ℤ) : Profile →L[ℂ] ℂ :=
  let A : Profile →ₗ[ℂ] ℂ :=
    { toFun := fun u => fourierCoeff u j
      map_add' := fun u v => congrFun (fourierCoeff.add (profile_integrable u)
        (profile_integrable v)) j
      map_smul' := fun c u => fourierCoeff.const_mul u c j }
  A.mkContinuous 1 fun u => by rw [one_mul]; exact coeff_le u j

lemma coeff_apply (j : ℤ) (u : Profile) : coeff j u = fourierCoeff u j := rfl

/-- A complex coefficient of an arbitrary lift. We use this for the first and
second derivatives to avoid picking an extension of the derivative on the circle. -/
def periodCoeff (j : ℤ) (f : ℝ → ℂ) :=
  ((2 * π : ℝ) : ℂ)⁻¹ * ∫ x in 0..(2 * π : ℝ), fourier (-j) (x : Space) * f x

lemma periodCoeff_eq (j : ℤ) (u : Space → ℂ) :
    periodCoeff j (fun x : ℝ => u x) = fourierCoeff u j := by
  rw [fourierCoeff_eq_intervalIntegral u j 0]
  simp [periodCoeff, Complex.real_smul]

lemma character_deriv (j : ℤ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => fourier j (y : Space)) (Complex.I * j * fourier j (x : Space)) x := by
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  convert hasDerivAt_fourier (2 * π) j x using 1
  push_cast
  field_simp

lemma character_cont (j : ℤ) : Continuous fun x : ℝ => fourier j (x : Space) :=
  continuous_iff_continuousAt.2 fun x => (character_deriv j x).continuousAt

lemma periodCoeff_add (j : ℤ) {u v : ℝ → ℂ} (hu : Continuous u) (hv : Continuous v) :
    periodCoeff j (fun x => u x + v x) = periodCoeff j u + periodCoeff j v := by
  unfold periodCoeff
  simp_rw [mul_add]
  rw [intervalIntegral.integral_add, mul_add]
  · exact ((character_cont (-j)).mul hu).intervalIntegrable _ _
  · exact ((character_cont (-j)).mul hv).intervalIntegrable _ _

lemma periodCoeff_mul (j : ℤ) (c : ℂ) (u : ℝ → ℂ) :
    periodCoeff j (fun x => c * u x) = c * periodCoeff j u := by
  unfold periodCoeff
  simp_rw [mul_left_comm (fourier (-j) (_ : Space)) c, intervalIntegral.integral_const_mul]
  ring

lemma periodCoeff_deriv (j : ℤ) {u : ℝ → ℂ} (hu : ContDiff ℝ 1 u) (hp : u (2 * π) = u 0) :
    periodCoeff j (deriv u) = Complex.I * j * periodCoeff j u := by
  have h := contDiff_one_iff_deriv.mp hu
  let w := fun x : ℝ => fourier (-j) (x : Space)
  let c : ℂ := Complex.I * (-j : ℤ)
  have hw : Continuous w := character_cont _
  have hc : Continuous (fun x => c * w x) := continuous_const.mul hw
  have h0 : w (2 * π) = w 0 := by
    dsimp only [w]
    rw [AddCircle.coe_period, AddCircle.coe_zero]
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := 0) (b := 2 * π) (u := w) (v := u) (u' := fun x => c * w x) (v' := deriv u)
    (fun x _ => character_deriv (-j) x) (fun x _ => (h.1 x).hasDerivAt)
    (hc.intervalIntegrable _ _) (h.2.intervalIntegrable _ _)
  simp_rw [h0, hp, sub_self, zero_sub, mul_assoc c, intervalIntegral.integral_const_mul] at he
  unfold periodCoeff
  rw [he]
  dsimp [c, w]
  push_cast
  ring

lemma coeff_second (u : Profile) (j : ℤ) (hu : ContDiff ℝ 2 (fun x : ℝ => u x)) :
    periodCoeff j (iteratedDeriv 2 (fun x : ℝ => u x)) =
      -(j : ℂ) ^ 2 * fourierCoeff u j := by
  let f : ℝ → ℂ := fun x => u x
  have hv : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hu).2.2
  have hp : (fun x => f (x + 2 * π)) = f := by
    ext1 x
    simp [f]
  have hp' : deriv f (2 * π) = deriv f 0 := by
    simpa [deriv_comp_add_const] using congrArg (fun g => deriv g (0 : ℝ)) hp
  have hp0 : f (2 * π) = f 0 := by simpa using congrFun hp 0
  change periodCoeff j (iteratedDeriv 2 f) = _
  rw [show (2 : ℕ) = 1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    periodCoeff_deriv j hv hp', periodCoeff_deriv j (hu.of_le (by norm_num)) hp0,
    periodCoeff_eq]
  ring_nf
  simp [Complex.I_sq]

def cubicProfile (u : Profile) : Profile :=
  ⟨fun X => (‖u X‖ ^ 2 : ℝ) • u X, by fun_prop⟩

lemma cubicProfile_cont : Continuous cubicProfile := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : Profile × Space => (‖z.1 z.2‖ ^ 2 : ℝ) • z.1 z.2)
  fun_prop

lemma forcing_cont {a : Data} (ha : a.Valid) : Continuous (forcing a) := by
  unfold forcing
  refine continuous_tsum ?_ (source_summable ha) ?_
  · intro i
    fun_prop
  · intro i x
    simp [Complex.norm_real, Real.norm_of_nonneg (ha.fhat_pos i).le]

end DelayedHopf
