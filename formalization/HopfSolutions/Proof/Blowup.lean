module

public import HopfSolutions.Proof.PairBounds

/-! Integral bounds in Lemma 2.1. The Ioc representation includes the full case of a vanishing input. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Clock


def rad (P Q v : ℝ) := (P-Q)^2*v+4*P*Q
def kernel (P Q v : ℝ) := Real.sqrt v / Real.sqrt (rad P Q v)

variable {P Q v : ℝ}

lemma rad_bounds (hp : 0 ≤ P) (hq : 0 ≤ Q) (hv : v ∈ Ioc (0:ℝ) 1) :
    v * (P+Q)^2 ≤ rad P Q v ∧ rad P Q v ≤ (P+Q)^2 := by
  unfold rad
  have h := sub_nonneg.mpr hv.2
  constructor
  · linarith [mul_nonneg (mul_nonneg hp hq) h]
  · linarith [mul_nonneg (sq_nonneg (P-Q)) h]

lemma rad_pos (hp : 0 ≤ P) (hq : 0 ≤ Q) (hs : 0 < P+Q) (hv : v ∈ Ioc (0:ℝ) 1) :
    0 < rad P Q v :=
  (mul_pos hv.1 (pow_pos hs 2)).trans_le (rad_bounds hp hq hv).1

lemma kernel_bounds (hp : 0 ≤ P) (hq : 0 ≤ Q) (hs : 0 < P+Q)
    (hv : v ∈ Ioc (0:ℝ) 1) :
    Real.sqrt v / (P+Q) ≤ kernel P Q v ∧ kernel P Q v ≤ 1 / (P+Q) := by
  have hr := Real.sqrt_pos.mpr (rad_pos hp hq hs hv)
  have hh := rad_bounds hp hq hv
  constructor
  · apply div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hr
    exact (Real.sqrt_le_sqrt hh.2).trans_eq (Real.sqrt_sq hs.le)
  · rw [kernel,div_le_div_iff₀ hr hs,one_mul,← Real.sqrt_sq hs.le,← Real.sqrt_mul hv.1.le]
    exact Real.sqrt_le_sqrt hh.1

lemma kernel_bound (hp : 0 ≤ P) (hq : 0 ≤ Q) (hs : 0 < P+Q) :
    ∀ᵐ v ∂(volume.restrict (Ioc (0:ℝ) 1)), ‖kernel P Q v‖ ≤ 1 / (P+Q) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  rw [Real.norm_of_nonneg (by unfold kernel; positivity)]
  exact (kernel_bounds hp hq hs hv).2

lemma kernel_meas (hp : 0 ≤ P) (hq : 0 ≤ Q) (hs : 0 < P+Q) :
    AEStronglyMeasurable (kernel P Q) (volume.restrict (Ioc (0:ℝ) 1)) := by
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioc
  have hc : Continuous (rad P Q) := by unfold rad; fun_prop
  exact Real.continuous_sqrt.continuousOn.div hc.sqrt.continuousOn
    (fun _ hv => (Real.sqrt_pos.mpr (rad_pos hp hq hs hv)).ne')

lemma integrable (hp : 0 ≤ P) (hq : 0 ≤ Q) (hs : 0 < P+Q) :
    IntervalIntegrable (kernel P Q) volume (0:ℝ) 1 := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
  exact (integrable_const (1/(P+Q))).mono' (kernel_meas hp hq hs) (kernel_bound hp hq hs)

lemma sqrt_integral : (∫ v in (0:ℝ)..1, Real.sqrt v) = 2/3 := by
  simp_rw [Real.sqrt_eq_rpow]
  rw [integral_rpow (Or.inl (by norm_num)),Real.one_rpow,Real.zero_rpow (by norm_num)]
  norm_num

lemma bounds (hp : 0 ≤ P) (hq : 0 ≤ Q) (hs : 0 < P+Q) :
    1 / 3 ≤ (P+Q) * blowup P Q ∧ (P+Q) * blowup P Q ≤ 1 / 2 := by
  have h := integrable hp hq hs
  have hl := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    ((Real.continuous_sqrt.intervalIntegrable 0 1).div_const (P+Q)) h
    (fun _ hv => (kernel_bounds hp hq hs (Ioo_subset_Ioc_self hv)).1)
  have hu := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one h
    (intervalIntegrable_const (c := 1/(P+Q))) (fun _ hv =>
      (kernel_bounds hp hq hs (Ioo_subset_Ioc_self hv)).2)
  rw [intervalIntegral.integral_div,sqrt_integral,div_le_iff₀ hs] at hl
  rw [intervalIntegral.integral_const,sub_zero,one_smul,le_div_iff₀ hs] at hu
  change 1 / 3 ≤ (P+Q) * ((∫ v in (0:ℝ)..1, kernel P Q v)/2) ∧
    (P+Q) * ((∫ v in (0:ℝ)..1, kernel P Q v)/2) ≤ 1 / 2
  constructor <;> linarith

lemma positive (hp : 0 ≤ P) (hq : 0 ≤ Q) (hs : 0 < P+Q) : 0 < blowup P Q :=
  pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/3)
    (bounds hp hq hs).1) hs.le

def speed (P Q : ℝ) := (blowup P Q)⁻¹

@[simp] lemma speed_zero : speed 0 0 = 0 := by simp [speed,blowup]

lemma speed_bounds (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    2*(P+Q) ≤ speed P Q ∧ speed P Q ≤ 3*(P+Q) := by
  rcases (add_nonneg hp hq).eq_or_lt with h|h
  · rw [show P = 0 by linarith,show Q = 0 by linarith]
    simp
  have hb := positive hp hq h
  have he := bounds hp hq h
  rw [speed,← one_div,le_div_iff₀ hb,div_le_iff₀ hb]
  constructor <;> linarith

end Clock
end DelayedHopf
