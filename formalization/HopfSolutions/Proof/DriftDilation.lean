module

public import HopfSolutions.Proof.DriftLimit

/-! Dilation averages and their scalar differential equation in the square-root variable. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Drift

open Bromwich
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {x y v t s r α ν B C D L K : ℝ} {w b c z : ℂ} {n : ℤ}
variable {P Q R S : Spectrum} {f g : ℝ → ℂ} {F G : ℝ → E}

def mean (f : ℝ → ℂ) (x : ℝ) := ∫ t, f (t^2*x) ∂Arc.unit
def res (ν : ℝ) (f : ℝ → ℂ) (x : ℝ) := f x - (ν:ℂ)*mean f x
def ratio (ν : ℝ) (f : ℝ → ℂ) (y : ℝ) := y^(-ν) • ∫ v in (0:ℝ)..y, f (v^2)

lemma sq_span (ht : t ∈ Icc (0:ℝ) 1) : t^2 ∈ Icc (0:ℝ) 1 :=
  ⟨sq_nonneg _,pow_le_one₀ ht.1 ht.2⟩

lemma scale_span (ht : t ∈ Icc (0:ℝ) 1) (hx : 0 ≤ x) : t*x ∈ Icc 0 x :=
  ⟨mul_nonneg ht.1 hx,mul_le_of_le_one_left hx ht.2⟩

lemma scale_unit (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    t*x ∈ Icc (0:ℝ) 1 := Icc_subset_Icc_right hx.2 (scale_span ht hx.1)

lemma mean_int (h : ContinuousOn f (Icc 0 1)) (hx : x ∈ Icc (0:ℝ) 1) :
    Integrable (fun t : ℝ => f (t^2*x)) Arc.unit := by
  have hh : ContinuousOn (fun t : ℝ => f (t^2*x)) (Icc 0 1) :=
    h.comp (by fun_prop) (fun _ ht => scale_unit (sq_span ht) hx)
  exact (hh.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

lemma mean_add (h : ContinuousOn f (Icc 0 1)) (k : ContinuousOn g (Icc 0 1))
    (hx : x ∈ Icc (0:ℝ) 1) :
    mean (fun t => f t + g t) x = mean f x + mean g x :=
  integral_add (mean_int h hx) (mean_int k hx)

lemma mean_sub (h : ContinuousOn f (Icc 0 1)) (k : ContinuousOn g (Icc 0 1))
    (hx : x ∈ Icc (0:ℝ) 1) :
    mean (fun t => f t - g t) x = mean f x - mean g x :=
  integral_sub (mean_int h hx) (mean_int k hx)

lemma volume_eq (f : ℝ → ℂ) (y : ℝ) :
    (∫ v in (0:ℝ)..y, f (v^2)) = y • mean f (y^2) := by
  have he (v : ℝ) : (y*v)^2 = v^2*y^2 := by ring
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun v => f (v^2)) y
  simp only [he,Arc.integral_unit,mul_zero,mul_one] at h
  exact h.symm

lemma ratio_eq (hy : 0 < y) (ν : ℝ) (f : ℝ → ℂ) :
    ratio ν f y = y^(1-ν) • mean f (y^2) := by
  rw [ratio,volume_eq,smul_smul,show 1-ν = -ν+1 by ring,Real.rpow_add_one hy.ne']

lemma ratio_deriv (h : ContinuousOn f (Icc 0 1)) (hy : y ∈ Ioo (0:ℝ) 1) (ν : ℝ) :
    HasDerivAt (ratio ν f) (y^(-ν) • res ν f (y^2)) y := by
  have hi : ContinuousOn (fun v : ℝ => f (v^2)) (Icc 0 1) :=
    h.comp (by fun_prop) (fun _ hv => sq_span hv)
  have hd := intervalIntegral.integral_hasDerivAt_right (a := 0) (b := y)
    (f := fun v : ℝ => f (v^2))
    (ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hy.1.le]
      exact hi.mono (Icc_subset_Icc_right hy.2.le)))
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hi.mono Ioo_subset_Icc_self) _ hy)
    (hi.continuousAt (Icc_mem_nhds hy.1 hy.2))
  convert (Real.hasDerivAt_rpow_const (p := -ν) (Or.inl hy.1.ne')).smul hd using 1
  · rfl
  rw [volume_eq,smul_smul,Real.rpow_sub_one hy.1.ne',mul_assoc,div_mul_cancel₀ _ hy.1.ne',
    res,smul_sub,mul_comm (-ν),mul_smul,neg_smul,smul_neg,sub_eq_add_neg,
    Complex.real_smul]
  simp [Complex.real_smul]

end Drift
end DelayedHopf
