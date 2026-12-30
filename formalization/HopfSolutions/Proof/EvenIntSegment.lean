module

public import HopfSolutions.Proof.EvenIntUnique

/-! Continuity and integration of histories on compact initial intervals. -/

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

lemma extend (hu : ContinuousOn U Below) (hx : x ∈ Below) :
    ∃ W : Spectrum, Continuous W ∧ EqOn U W (Icc 0 x) := by
  refine ⟨fun t => U (min x (max 0 t)),hu.comp_continuous
    (continuous_const.min (continuous_const.max continuous_id)) (fun t =>
      initial_seg hx ⟨le_min hx.1 (le_max_left ..),min_le_left ..⟩),?_⟩
  intro t ht
  simp only [max_eq_right ht.1,min_eq_right ht.2]

lemma prim_below (hu : ContinuousOn U Below) : ContinuousOn (prim U) Below := by
  intro x hx
  obtain ⟨r,hr,hr'⟩ := exists_between hx.2
  have h₁ := hx.1.trans hr.le
  have hi := intervalIntegral.continuousOn_primitive_interval'
    (below_int hu ⟨h₁,hr'⟩) (a := 0) (by rw [uIcc_of_le h₁]; exact ⟨le_rfl,h₁⟩)
  rw [uIcc_of_le h₁] at hi
  apply (hi x ⟨hx.1,hr.le⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with v hv hv'
  exact ⟨hv.1,hv'.le⟩

lemma history_int (hd : ContinuousOn D Span) (hu : ContinuousOn U Below) (hx : x ∈ Below) :
    IntervalIntegrable (convTime D U) volume 0 x := by
  obtain ⟨L,hl,el⟩ := extend (hd.mono Ico_subset_Icc_self) hx
  obtain ⟨W,hw,ew⟩ := extend hu hx
  apply ContinuousOn.intervalIntegrable_of_Icc hx.1
  refine ((convTime_cont hl.continuousOn hw.continuousOn).mono
    (show Icc 0 x ⊆ Ici 0 from Icc_subset_Ici_self)).congr ?_
  intro t ht
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  intro v hv
  simp only [el (show t-v ∈ Icc 0 x from
    ⟨sub_nonneg.mpr hv.2,(sub_le_self _ hv.1).trans ht.2⟩),
    ew (show v ∈ Icc 0 x from ⟨hv.1,hv.2.trans ht.2⟩)]

lemma reverse_vol (D U : Spectrum) (x : ℝ) :
    convTime D U x = ∫ v in (0:ℝ)..x, Arc.mul (D v) (U (x-v)) := by
  have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := x)
    (fun v => Arc.mul (D v) (U (x-v))) x
  simp only [sub_sub_cancel,sub_self,sub_zero] at he
  exact he

end EvenIntegral
end DelayedHopf
