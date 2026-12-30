module

public import HopfSolutions.Proof.EnclosureKernel

/-! Cumulative bounds for the two spectra and their complex primitives. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Enclosure

open Arc EvenFlow


structure Model (w : ℂ) (a : Fields)  : Prop extends Fixed w 1 0 a where
  unitary : ‖w‖ = 1
  left : w.re ≤ 0

structure Trace (U : Spectrum) : Prop where
  good : Input U
  int : IntegrableOn U Span
  shape : ∀ x ∈ Span, Shape 0 (U x)

def start : Side → Modes
  | .plus => atom 0
  | .minus => 0

def prim (a : Fields) (i : Side) (x : ℝ) : Modes :=
  start i + ∫ t in (0:ℝ)..x, component a i t

structure Stock (U : Spectrum) (x A B H : ℝ) : Prop where
  cen : (∫ t in (0:ℝ)..x, ‖U t 0‖) ≤ A
  two : (∫ t in (0:ℝ)..x, ‖second (U t)‖) ≤ B
  high : (∫ t in (0:ℝ)..x, ‖tail (U t)‖) ≤ H

variable {w : ℂ} {a : Fields} {x A B H : ℝ} {i : Side} {U : Spectrum}

lemma Model.trace (s : Model w a) (i : Side) : Trace (component a i) := by
  refine ⟨component_input s.cont i,?_,?_⟩
  · cases i
    · exact (fWeight_on.smul_continuousOn (s.cont.fst.smul
        (continuousOn_const (c := atom 0))) isCompact_Icc).add
        (s.cont.snd.fst.integrableOn_compact isCompact_Icc)
    exact s.cont.snd.snd.integrableOn_compact isCompact_Icc
  intro x hx
  cases i
  · simp only [component,real_scale]
    exact ((atom_shape.scale _).scale _).add (s.shapes _ hx).1
  exact (s.shapes _ hx).2.2

lemma Trace.map {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u : Trace U) (L : Modes →L[ℂ] E) :
    IntegrableOn (fun t => L (U t)) Span :=
  L.integrable_comp u.int

lemma Trace.cen (u : Trace U) (hx : x ∈ Span) :
    IntervalIntegrable (fun t => ‖U t 0‖) volume 0 x := (span_int (u.map (atMode 0)) hx).norm

lemma Trace.two (u : Trace U) (hx : x ∈ Span) :
    IntervalIntegrable (fun t => ‖second (U t)‖) volume 0 x := (span_int (u.map second) hx).norm

lemma Trace.high (u : Trace U) (hx : x ∈ Span) :
    IntervalIntegrable (fun t => ‖tail (U t)‖) volume 0 x := (span_int (u.map tail) hx).norm

lemma Trace.rest (u : Trace U) (hx : x ∈ Span) :
    IntervalIntegrable (fun t => ‖off (U t)‖) volume 0 x := (span_int (u.map off) hx).norm

lemma Stock.rest (c : Stock U x A B H) (u : Trace U) (hx : x ∈ Span) :
    (∫ t in (0:ℝ)..x, ‖off (U t)‖) ≤ B+H := by
  have ht := u.two hx
  have hh := u.high hx
  apply (intervalIntegral.integral_mono_on hx.1 (u.rest hx) (ht.add hh)
    (fun t hv => off_le (u.shape t ⟨hv.1,hv.2.trans hx.2⟩))).trans
  rw [intervalIntegral.integral_add ht hh]
  exact add_le_add c.two c.high

lemma Stock.pos (c : Stock U x A B H) (hx : x ∈ Span) : 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ H :=
  ⟨(intervalIntegral.integral_nonneg hx.1 (fun _ _ => norm_nonneg _)).trans c.cen,
   (intervalIntegral.integral_nonneg hx.1 (fun _ _ => norm_nonneg _)).trans c.two,
   (intervalIntegral.integral_nonneg hx.1 (fun _ _ => norm_nonneg _)).trans c.high⟩

lemma start_shape (i : Side) : Shape 0 (start i) := by
  cases i
  · exact atom_shape
  exact zero_shape

lemma prim_shape (s : Model w a) (i : Side) (hx : x ∈ Span) :
    Shape 0 (prim a i x) := by
  apply (start_shape i).add
  rw [integral_open hx.1]
  have hs : Ioo 0 x ⊆ Span := fun _ ht => ⟨ht.1.le,ht.2.le.trans hx.2⟩
  exact shape_int ((s.trace i).int.mono_set hs)
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ hv => (s.trace i).shape _ (hs hv))

lemma start_second (i : Side) : second (start i) = 0 := by
  cases i <;> norm_num [start,second_apply,atom_apply]

lemma start_tail (i : Side) : tail (start i) = 0 := by
  cases i
  · exact tail_atom
  exact map_zero _

lemma prim_second (s : Model w a) (i : Side) (hx : x ∈ Span) :
    second (prim a i x) = ∫ t in (0:ℝ)..x, second (component a i t) := by
  rw [prim,map_add,start_second,zero_add,← second.intervalIntegral_comp_comm (span_int (s.trace i).int hx)]

lemma Stock.prim_second_le (c : Stock (component a i) x A B H) (s : Model w a) (hx : x ∈ Span) :
    ‖second (prim a i x)‖ ≤ B := by
  rw [prim_second s i hx]
  exact (intervalIntegral.norm_integral_le_integral_norm hx.1).trans c.two

lemma Stock.prim_tail_le (c : Stock (component a i) x A B H) (s : Model w a) (hx : x ∈ Span) :
    ‖tail (prim a i x)‖ ≤ H := by
  rw [prim,map_add,start_tail,zero_add,← tail.intervalIntegral_comp_comm (span_int (s.trace i).int hx)]
  exact (intervalIntegral.norm_integral_le_integral_norm hx.1).trans c.high

end Enclosure
end DelayedHopf
