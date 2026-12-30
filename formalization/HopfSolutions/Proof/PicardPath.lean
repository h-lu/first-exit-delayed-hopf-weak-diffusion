module

public import HopfSolutions.Proof.PicardUniform

/-! A real path in the previously verified local energy framework. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Picard

open Metric Persist
variable {a : Data} {η χ s t r R x y v δ A B C D H K M P : ℝ}
variable {X : Space} {f g : ℂ → ℂ} {u : Trajectory} {z w : ℂ} {n m : ℕ}

variable {d : Frame} {l : Filter Frame} {F G U W V : Family}
variable {k b : ℝ} {κ : Frame → ℝ} {φ ψ : ℝ → ℂ}

structure Smooth (a : Data) (F : Family) (d : Frame) : Prop where
  source : RegularAt d (1/2) (F d)
  field : RegularAt d (1/2) (Picard.field a F d)
  rate : RegularAt d (1/2) (rateField a F d)
  away : ∀ t ∈ (life d.η), ∀ z ∈ patch d (1/2), initial d t z ≠ 0

lemma Approximation.smooth (h : Approximation a l F) (q : Regime a l) :
    ∀ᶠ d in l, Smooth a F d := by
  have hr : (1:ℝ)/2 ≤ 3/4 := by norm_num
  filter_upwards [h.reg.narrow hr,(h.field_reg q).narrow hr,(h.speed_reg q).narrow hr,
    (initial_away q).narrow (by norm_num : (1:ℝ)/2 ≤ 1)] with d hf hs ht hn
  exact ⟨hf,hs,ht,hn⟩

lemma Smooth.path (h : Smooth a F d) (hb : Accuracy a F d B) :
    LocalPDE.Path 0 (1/d.η) (reach d.η) B (localize (Picard.field a F) d) (localize (rateField a F) d) := by
  refine ⟨fun _ ht => (local_smooth h.field ht).continuous,
    fun x _ => h.field.time _ (project_in d x),fun _ ht =>
      local_smooth h.field (mem_Icc_of_Ioo ht),
    fun _ ht => (local_smooth h.rate (mem_Icc_of_Ioo ht)).continuous,
    fun _ ht x _ => ?_,fun _ ht x _ => ?_,B,fun _ ht x _ => ?_⟩
  · exact (field_deriv a h.source (mem_Icc_of_Ioo ht) (project_in d x)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  · simpa only [localize,axis,scale_zero,mul_one] using hb.solution _ ht _ (project_in d x)
  simpa only [localize,axis,scale_zero,mul_one] using hb.rate _ (mem_Icc_of_Ioo ht) _ (project_in d x)

end Picard
end DelayedHopf
