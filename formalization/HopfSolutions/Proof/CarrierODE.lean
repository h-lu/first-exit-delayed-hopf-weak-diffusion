module

public import HopfSolutions.Proof.Speed
public import HopfSolutions.Proof.Forward

/-! The incoming pair as a dissipative cubic equation on two complex coordinates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Carrier


scoped instance : Fintype Side :=
  ⟨{.plus,.minus}, by intro i; cases i <;> simp⟩

abbrev State := Side → ℂ

def intensity (u : State) (i : Side) : ℝ := ‖u i‖ ^ 2 + 2 * ‖u i.other‖ ^ 2

def rhs (χ : ℝ) (u : State) : State := fun i => -beta χ * u i * intensity u i

lemma intensity_nonneg (u : State) (i : Side) : 0 ≤ intensity u i := by
  unfold intensity
  positivity

lemma intensity_le (u : State) (i : Side) : ‖u i‖^2 ≤ intensity u i :=
  le_add_of_nonneg_right (by positivity)

lemma intensity_mul (z : ℂ) (u : State) (i : Side) :
    intensity (z • u) i = ‖z‖^2 * intensity u i := by
  simp only [intensity,Pi.smul_apply,norm_smul,mul_pow]
  ring

lemma rhs_mul (χ : ℝ) (z : ℂ) (u : State) (i : Side) :
    rhs χ (z • u) i = z * (‖z‖^2:ℝ) * rhs χ u i := by
  simp only [rhs,Pi.smul_apply,smul_eq_mul,intensity_mul]
  push_cast
  ring

lemma smooth (χ : ℝ) : ContDiff ℝ 1 (rhs χ) := by
  apply contDiff_pi.mpr
  intro i
  have hc (j : Side) : ContDiff ℝ 1 (fun u : State => u j) := contDiff_apply _ _ _
  have hi : ContDiff ℝ 1 (fun u : State => intensity u i) :=
    ((hc i).norm_sq ℝ).add (contDiff_const.mul ((hc i.other).norm_sq ℝ))
  exact (contDiff_const.mul (hc i)).mul (Complex.ofRealCLM.contDiff.comp hi)

lemma rhs_power (χ : ℝ) (u : State) (i : Side) :
    inner ℝ (u i) (rhs χ u i) = -‖u i‖^2 * intensity u i := by
  rw [Complex.inner, rhs, show -beta χ * u i * ↑(intensity u i) * conj (u i) =
    -beta χ * (u i * conj (u i)) * ↑(intensity u i) by ring,Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  simp [beta,-Complex.ofReal_pow]

lemma inward (χ : ℝ) : Flow.Inward (rhs χ) := by
  intro u T p hp ht
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg u)]
  intro i
  let g := fun t => ‖p t i‖^2
  have hd (t : ℝ) (h : t ∈ Icc 0 T) :
      HasDerivAt g (2 * (-‖p t i‖^2 * intensity (p t) i)) t := by
    rw [← rhs_power χ]
    exact (hasDerivAt_pi.mp (hp.2 t h) i).norm_sq
  have hmono : AntitoneOn g (Icc 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun t h => (hd t h).continuousAt.continuousWithinAt)
      (f' := fun t => 2 * (-‖p t i‖^2 * intensity (p t) i))
    · exact fun t h => (hd t (interior_subset h)).hasDerivWithinAt
    · exact fun t _ => mul_nonpos_of_nonneg_of_nonpos zero_le_two
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (intensity_nonneg _ _))
  have he := hmono (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  unfold g at he
  rw [hp.1] at he
  exact (le_of_sq_le_sq he (norm_nonneg _)).trans (norm_le_pi_norm u i)

def solution (χ : ℝ) (x : State) := Flow.path (smooth χ) (inward χ) x

lemma solution_zero (χ : ℝ) (x : State) : solution χ x 0 = x := Flow.path_zero _ _ _

lemma solution_deriv (χ : ℝ) (x : State) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (solution χ x) (rhs χ (solution χ x t)) t :=
  Flow.path_deriv _ _ _ ht

lemma solution_limit (χ : ℝ) (x : State) :
    Tendsto (solution χ x) (𝓝[>] 0) (𝓝 x) := Flow.path_tendsto _ _ _

lemma solution_le (χ : ℝ) (x : State) {t : ℝ} (ht : 0 ≤ t) :
    ‖solution χ x t‖ ≤ ‖x‖ := Flow.path_le _ _ _ ht

lemma solution_cont (χ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (fun x => solution χ x t) := Flow.path_continuous _ _ ht

end Carrier
end DelayedHopf
