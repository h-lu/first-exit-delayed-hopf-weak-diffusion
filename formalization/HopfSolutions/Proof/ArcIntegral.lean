module

public import HopfSolutions.Proof.ArcEntropy

/-! Sequence integrals and their exact coordinates in the frozen inverse systems. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


variable {A B C : Spectrum} {ξ : ℝ}

def tri (A B C : Spectrum) (ξ : ℝ) (p : Plane) :=
  mul (mul (A (p.1*ξ)) (B (p.2*ξ))) (C (part p*ξ))

def pair (A B : Spectrum) (ξ : ℝ) (t : ℝ) :=
  mul (A (t*ξ)) (B ((1-t)*ξ))

def average3 (A B C : Spectrum) (ξ : ℝ) : Modes := ∫ p, tri A B C ξ p ∂dir
def average2 (A B : Spectrum) (ξ : ℝ) : Modes := ∫ t, pair A B ξ t ∂arcMeasure

lemma in_time (hξ : ξ ∈ Icc (0:ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    t*ξ ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg ht.1 hξ.1,(mul_le_of_le_one_left hξ.1 ht.2).trans hξ.2⟩

lemma reflect_time {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 1-t ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩

lemma tri_cont (hA : ContinuousOn A (Icc 0 1)) (hB : ContinuousOn B (Icc 0 1))
    (hC : ContinuousOn C (Icc 0 1)) (hξ : ξ ∈ Icc (0:ℝ) 1) :
    ContinuousOn (tri A B C ξ) triangle := by
  have hu : ContinuousOn (fun p : Plane => A (p.1*ξ)) triangle :=
    hA.comp (by fun_prop) (fun _ h => in_time hξ (coords h).1)
  have hv : ContinuousOn (fun p : Plane => B (p.2*ξ)) triangle :=
    hB.comp (by fun_prop) (fun _ h => in_time hξ (coords h).2.1)
  have hw : ContinuousOn (fun p : Plane => C (part p*ξ)) triangle :=
    hC.comp (by unfold part; fun_prop) (fun _ h => in_time hξ (coords h).2.2)
  exact (mul.continuous.comp_continuousOn ((mul.continuous.comp_continuousOn hu).clm_apply hv)).clm_apply hw

lemma pair_cont (hA : ContinuousOn A (Icc 0 1)) (hB : ContinuousOn B (Icc 0 1))
    (hξ : ξ ∈ Icc (0:ℝ) 1) : ContinuousOn (pair A B ξ) (Icc 0 1) := by
  have hu : ContinuousOn (fun t : ℝ => A (t*ξ)) (Icc 0 1) :=
    hA.comp (by fun_prop) (fun _ h => in_time hξ h)
  have hv : ContinuousOn (fun t : ℝ => B ((1-t)*ξ)) (Icc 0 1) :=
    hB.comp (by fun_prop) (fun _ h => in_time hξ (reflect_time h))
  exact (mul.continuous.comp_continuousOn hu).clm_apply hv

lemma eval_int {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → Modes}
    (hf : Integrable f μ) (n : ℤ) :
    (∫ x, f x ∂μ) n = ∫ x, f x n ∂μ :=
  ((atMode n).integral_comp_comm hf).symm

lemma triple_eq (hA : ContinuousOn A (Icc 0 1)) (hC : ContinuousOn C (Icc 0 1))
    (hξ : ξ ∈ Icc (0:ℝ) 1) (n : ℤ) :
    average3 A A C ξ n = triple A C ξ n := by
  have h := tri_cont hA hA hC hξ
  have hh : ContinuousOn (fun p => tri A A C ξ p n) triangle := (atMode n).continuous.comp_continuousOn h
  rw [average3,eval_int (dir_int h),dir_eq hh,triple]
  apply intervalIntegral.integral_congr
  intro x _
  apply intervalIntegral.integral_congr
  intro y _
  simp only [density,Complex.real_smul,Complex.ofReal_inv,tri,mul_apply,part,div_eq_mul_inv]
  rw [mul_comm]
  rfl

lemma double_eq (hA : ContinuousOn A (Icc 0 1)) (hC : ContinuousOn C (Icc 0 1))
    (hξ : ξ ∈ Icc (0:ℝ) 1) (n : ℤ) :
    average2 A C ξ n = double A C ξ n := by
  rw [average2,eval_int (arc_int (pair_cont hA hC hξ)),arcsine,double]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [edge,Complex.real_smul,Complex.ofReal_inv,pair,mul_apply,div_eq_mul_inv]
  rw [mul_comm]

end Arc
end DelayedHopf
