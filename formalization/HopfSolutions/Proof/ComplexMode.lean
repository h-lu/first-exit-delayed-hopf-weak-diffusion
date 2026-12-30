module

public import HopfSolutions.Proof.GaussBounds
public import Mathlib.Analysis.Complex.CauchyIntegral

/-! The analytic linear mode with its exact entrance transient and its incident-wave decomposition. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Initial


def primitive (z : ℂ) := Complex.exp (-(z^2/2)) * half (-z)

lemma primitive_deriv (z : ℂ) :
    HasDerivAt primitive (Complex.exp (-(z^2/2))) z := by
  convert ((((hasDerivAt_id' z).pow 2).div_const 2).neg.cexp.mul
    ((half_deriv (-z)).comp z (hasDerivAt_id' z).neg)) using 1
  · rfl
  simp only [Function.comp_apply,Nat.cast_ofNat,Pi.pow_apply,Pi.neg_apply]
  ring

def arg (a : Data) (η : ℝ) (j : ℤ) (s : ℂ) : ℂ := (s - zeta a η j)/(η:ℂ)^2
def quad (a : Data) (η : ℝ) (j : ℤ) (s : ℂ) := (arg a η j s)^2/2
def start (a : Data) (η : ℝ) (j : ℤ) := arg a η j (-a.T)
def past (a : Data) (η : ℝ) (j : ℤ) (s : ℂ) :=
  Complex.exp (quad a η j s - quad a η j (-a.T)) * half (-start a η j)
def exactMode (a : Data) (η : ℝ) (s : ℂ) (j : ℤ) :=
  (fhat a j:ℂ) * (half (-arg a η j s) - past a η j s)
def gaussianMode (a : Data) (η : ℝ) (s : ℂ) (j : ℤ) :=
  (fhat a j:ℂ) * (normal * Complex.exp (quad a η j s))

lemma half_entire : Differentiable ℂ half := fun z => (half_deriv z).differentiableAt

lemma entire (a : Data) (η : ℝ) (j : ℤ) :
    Differentiable ℂ (fun s => exactMode a η s j) := by
  unfold exactMode past quad arg
  have := half_entire
  fun_prop

lemma split (a : Data) (η : ℝ) (s : ℂ) (j : ℤ) :
    exactMode a η s j - gaussianMode a η s j =
      -(fhat a j:ℂ) * (half (arg a η j s) + past a η j s) := by
  rw [exactMode,gaussianMode,quad,← half_reflect]
  ring

lemma quad_phase (a : Data) (η : ℝ) (j : ℤ) (s : ℝ) :
    quad a η j s = phase a η j s := by
  unfold quad arg phase eps
  push_cast
  rw [div_pow,← pow_mul,div_div]
  rw [mul_comm ((η:ℂ)^(2*2))]

lemma exact_linear {η : ℝ} (he : 0 < η) (a : Data) (s : ℝ) (j : ℤ) :
    exactMode a η s j = lin a η s j := by
  have hη := Complex.ofReal_ne_zero.mpr he.ne'
  let H (t : ℝ) := (η:ℂ)^2 * primitive (arg a η j t)
  have hd (t : ℝ) : HasDerivAt H (Complex.exp (-phase a η j t)) t := by
    convert (((primitive_deriv (arg a η j t)).comp t
      (((hasDerivAt_id' t).ofReal_comp.sub_const (zeta a η j)).div_const ((η:ℂ)^2))).const_mul
        ((η:ℂ)^2)) using 1
    · rfl
    rw [← quad_phase,quad]
    push_cast
    field_simp
  have hc : Continuous (fun t : ℝ => Complex.exp (-phase a η j t)) :=
    continuous_iff_continuousAt.mpr fun t => (phase_deriv a η j t).neg.cexp.continuousAt
  rw [lin,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable _ _),← quad_phase,exactMode,past]
  unfold H primitive quad start
  push_cast
  simp only [Complex.exp_sub,Complex.exp_neg]
  have h0 := Complex.exp_ne_zero (arg a η j s ^ 2 / 2)
  have h1 := Complex.exp_ne_zero (arg a η j (-a.T) ^ 2 / 2)
  field_simp


def sectionTime (a : Data) (η : ℝ) (z : ℂ) := (s₀ a η:ℂ) + (η:ℂ)^3*z
def linearTrace (a : Data) (η : ℝ) : Trace := fun z => exactMode a η (sectionTime a η z)
def beamTrace (a : Data) (η : ℝ) : Trace := fun z => gaussianMode a η (sectionTime a η z)

lemma section_real (a : Data) (η t : ℝ) : sectionTime a η t = (slow a η t:ℂ) := by
  simp [sectionTime,slow]

lemma trace_entire (a : Data) (η : ℝ) (j : ℤ) :
    AnalyticOnNhd ℂ (fun z => linearTrace a η z j) Set.univ :=
  (show Differentiable ℂ (fun z => linearTrace a η z j) from
    (entire a η j).comp (show Differentiable ℂ (sectionTime a η) by unfold sectionTime; fun_prop)).differentiableOn.analyticOnNhd isOpen_univ

variable {a : Data}

lemma arg_re (ha : a.Valid) (η : ℝ) (j : ℤ) (s : ℂ) :
    (arg a η j s).re = (s.re - a.R * eps η * (j:ℝ)^2)/η^2 := by
  rw [arg,← Complex.ofReal_pow,Complex.div_ofReal_re,Complex.sub_re,zeta_re' ha]

lemma arg_im (a : Data) (η : ℝ) (j : ℤ) (s : ℂ) :
    (arg a η j s).im = (s.im - omega a η j)/η^2 := by
  rw [arg,← Complex.ofReal_pow,Complex.div_ofReal_im,Complex.sub_im]
  simp [zeta]

lemma quad_re (ha : a.Valid) (η : ℝ) (j : ℤ) (s : ℂ) :
    (quad a η j s).re =
      ((s.re - a.R * eps η * (j:ℝ)^2)^2 - (s.im-omega a η j)^2)/(2*eps η) := by
  rw [quad,Complex.div_ofNat_re,sq,Complex.mul_re,arg_re ha,arg_im,← sq,← sq ((s.im-omega a η j)/η^2)]
  simp only [div_pow,← sub_div,div_div,eps,← pow_mul]
  ring

end Initial
end DelayedHopf
