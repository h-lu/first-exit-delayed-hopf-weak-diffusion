module

public import HopfSolutions.Proof.EvenIntHistory

/-! Integration by parts for the time multiplier and the four terms of the forcing. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace EvenIntegral

open Emission Bromwich EvenFlow

variable {a : Data} {b : Setup} {Y : Inner} {K x t v r B C L : ℝ} {z c w h k : ℂ} {n : ℤ}
variable {P Q R S D E U V : Spectrum} {A G H J : ℂ → Modes}

def drive (h k : ℂ) (D E U V : Spectrum) (x : ℝ) :=
  h • D x + k • E x + convTime D U x + convTime E V x

lemma prim_at (hi : IntervalIntegrable U volume 0 x) (n : ℤ) :
    prim U x n = ∫ t in (0:ℝ)..x, U t n :=
  ((Arc.atMode n).intervalIntegral_comp_comm hi).symm

lemma driven (hd : ContinuousOn D Span) (he : ContinuousOn E Span)
    (hu : ContinuousOn U Below) (hv : ContinuousOn V Below)
    (hx : x ∈ Below) (h k : ℂ) :
    IntervalIntegrable (drive h k D E U V) volume 0 x ∧
    prim (prim U) x + prim (drive h k D E U V) x = source h k D E (prim U) (prim V) x := by
  have a : IntervalIntegrable (fun t => h • D t) volume 0 x :=
    (below_int (hd.mono Ico_subset_Icc_self) hx).smul h
  have b : IntervalIntegrable (fun t => k • E t) volume 0 x :=
    (below_int (he.mono Ico_subset_Icc_self) hx).smul k
  have c := history_int hd hu hx
  have d := history_int he hv hx
  have hab : IntervalIntegrable (fun t => h • D t + k • E t) volume 0 x := a.add b
  have habc : IntervalIntegrable (fun t => h • D t + k • E t + convTime D U t)
      volume 0 x := hab.add c
  refine ⟨habc.add d,?_⟩
  have hh : prim (drive h k D E U V) x =
      h • prim D x + k • prim E x + prim (convTime D U) x + prim (convTime E V) x := by
    unfold prim drive
    erw [intervalIntegral.integral_add habc d,intervalIntegral.integral_add hab c,
      intervalIntegral.integral_add a b,intervalIntegral.integral_smul,
      intervalIntegral.integral_smul]
    rfl
  rw [hh,prim_history hd hu hx,prim_history he hv hx,source]
  abel

lemma time_prim (hu : ContinuousOn U Below) (hx : x ∈ Below) :
    prim (timesX U) x = (x:ℂ) • prim U x - prim (prim U) x := by
  have hc : ContinuousOn (prim U) (uIcc 0 x) := by
    rw [uIcc_of_le hx.1]
    exact (prim_below hu).mono (initial_seg hx)
  have ht : ∀ t ∈ Ioo (min (0:ℝ) x) (max 0 x), HasDerivAt (prim U) (U t) t := by
    rw [min_eq_left hx.1,max_eq_right hx.1]
    exact fun t ht => below_deriv hu ⟨ht.1,ht.2.trans hx.2⟩
  have he := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivAt
    (u := fun t : ℝ => (t:ℂ)) (u' := fun _ => (1:ℂ))
    Complex.continuous_ofReal.continuousOn hc (fun t _ => Complex.ofRealCLM.hasDerivAt)
    ht intervalIntegrable_const (below_int hu hx)
  simpa only [Complex.ofReal_zero,zero_smul,sub_zero,one_smul] using! he

lemma time_entry (hu : ContinuousOn U Below) (hx : x ∈ Below) (n : ℤ) :
    (∫ t in (0:ℝ)..x, (t:ℂ)*U t n) = x*prim U x n - prim (prim U) x n := by
  have ht : ContinuousOn (timesX U) Below := Complex.continuous_ofReal.continuousOn.smul hu
  have he := congrArg (fun u : Modes => u n) (time_prim hu hx)
  simp only [Arc.sub_apply,Arc.smul_apply,prim_at (below_int ht hx)] at he
  exact he

end EvenIntegral
end DelayedHopf
