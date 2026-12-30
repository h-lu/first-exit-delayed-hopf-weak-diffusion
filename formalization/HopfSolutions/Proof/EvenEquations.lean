module

public import HopfSolutions.Proof.PhysicalKernel

/-! Equivalence of the coefficientwise statement with the sequence form of the even equations. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace EvenFlow

open Arc


variable {w h k : ℂ} {A C U V L : Spectrum} {x : ℝ}

def convTime (L U : Spectrum) (x : ℝ) := ∫ v in (0:ℝ)..x, mul (L (x-v)) (U v)

def rhs (w h k : ℂ) (i : Side) (U V : Spectrum) (x : ℝ) :=
  h • common w x + k • cross w i x + convTime (common w) U x + convTime (cross w i) V x

structure System (w h k : ℂ) (U V : Spectrum) : Prop where
  u : ContinuousOn U Below
  v : ContinuousOn V Below
  parity : ∀ x ∈ Below, ∀ n : ℤ, Odd n → U x n = 0 ∧ V x n = 0
  plus : ∀ x ∈ Interior, ∀ n : ℤ, Even n →
    ((x:ℂ)-symbol n)*U x n = rhs w h k .plus U V x n
  minus : ∀ x ∈ Interior, ∀ n : ℤ, Even n →
    (w*x-symbol n)*V x n = w*rhs w k h .minus V U x n

lemma convTime_int (hl : ContinuousOn L Span) (hu : ContinuousOn U Below) (hx : x ∈ Below) :
    IntervalIntegrable (fun v => mul (L (x-v)) (U v)) volume 0 x := by
  have hk : ContinuousOn (fun v => L (x-v)) (Icc (0:ℝ) x) :=
    hl.comp (by fun_prop) (fun _ hv => sub_mem (Ico_subset_Icc_self hx) hv)
  exact (Arc.continuous_mul.comp_continuousOn (hk.prodMk
    (hu.mono (initial_seg hx)))).intervalIntegrable_of_Icc hx.1

lemma vol_eq {M : ℝ → ℤ → ℂ} (hl : ContinuousOn L Span)
    (he : ∀ y ∈ Span, M y = (L y : ℤ → ℂ))
    (hu : ContinuousOn U Below) (hx : x ∈ Interior) (n : ℤ) :
    vol M U x n = convTime L U x n := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le).mp
    (convTime_int hl hu (Ioo_subset_Ico_self hx))
  rw [vol,convTime,integral_open hx.1.le,integral_open hx.1.le,eval_int hi]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v hv
  simp only [he _ (sub_mem (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hv)),mul_apply]

lemma system_iff (hw : w ∈ zone) (he : Kernels w A C) :
    EvenSystem w h k A C U V ↔ System w h k U V := by
  have hd := physicalK_cont hw .plus .minus
  have hb := cross_cont hw .plus
  have hf := cross_cont hw .minus
  constructor
  · rintro ⟨hu,hv,_,hp,hh⟩
    refine ⟨hu,hv,hp,fun x hx n hn => ?_,fun x hx n hn => ?_⟩
    · have ht := (hh x hx n hn).1
      rw [he.D _ (Ioo_subset_Icc_self hx),he.B _ (Ioo_subset_Icc_self hx),
        vol_eq hd he.D hu hx,vol_eq hb he.B hv hx] at ht
      exact ht
    have ht := (hh x hx n hn).2
    rw [he.D _ (Ioo_subset_Icc_self hx),he.F _ (Ioo_subset_Icc_self hx),
      vol_eq hd he.D hv hx,vol_eq hf he.F hu hx] at ht
    exact ht
  intro hs
  refine ⟨hs.u,hs.v,fun x hx => ?_,hs.parity,fun x hx n hn => ?_⟩
  · rw [he.D x hx,he.B x hx,he.F x hx]
    exact ⟨summed _,summed _,summed _⟩
  have ht := Ioo_subset_Icc_self hx
  rw [he.D x ht,he.B x ht,he.F x ht,vol_eq hd he.D hs.u hx,vol_eq hb he.B hs.v hx,
    vol_eq hd he.D hs.v hx,vol_eq hf he.F hs.u hx]
  exact ⟨hs.plus x hx n hn,hs.minus x hx n hn⟩

end EvenFlow
end DelayedHopf
