module

public import HopfSolutions.Proof.EnclosureRates

/-! Exact increments of the five primitives on closed time intervals. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Enclosure

open Arc EvenFlow


variable {w : ℂ} {a : Fields} {C : Cell} {l h r : ℝ}

lemma across {E : Type} [NormedAddCommGroup E] {f : ℝ → E} (hi : IntegrableOn f Span)
    (hl : l ∈ Span) (hr : r ∈ Span) : IntervalIntegrable f volume l r :=
  (span_int hi hl).symm.trans (span_int hi hr)

lemma sum_int {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hi : IntegrableOn f Span) (hl : l ∈ Span) (hr : r ∈ Span) :
    (∫ t in (0:ℝ)..r, f t) = (∫ t in (0:ℝ)..l, f t) + ∫ t in l..r, f t :=
  (intervalIntegral.integral_add_adjacent_intervals (span_int hi hl) (across hi hl hr)).symm

lemma y_change (s : Model w a) (hl : l ∈ Span) (hr : r ∈ Span) :
    (a r).1 = (a l).1 - ∫ t in l..r, gWeight t • G w 1 0 a t := by
  rw [s.y hl,s.y hr,integrate,integrate,sum_int (integrate_on (G_cont s.zone 1 0 s.cont)) hl hr,
    sub_add_eq_sub_sub]

lemma prim_change (s : Model w a) (i : Side) (hl : l ∈ Span) (hr : r ∈ Span) :
    prim a i r = prim a i l + ∫ t in l..r, component a i t := by
  rw [prim,prim,sum_int (s.trace i).int hl hr,add_assoc]

lemma f_change (s : Model w a) (hl : l ∈ Span) (hr : r ∈ Span) (ho : l ≤ r) :
    (Q a r).f = (Q a l).f + ∫ t in l..r, fWeight t • (a t).1 := by
  change prim a .plus r 0 = prim a .plus l 0 + _
  rw [prim_change s _ hl hr,Arc.add_apply,← atMode_apply 0 (∫ t in l..r, component a .plus t),
    ← (atMode 0).intervalIntegral_comp_comm (across (s.trace .plus).int hl hr)]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ho]
  exact fun t ht => component_center s.shapes ⟨hl.1.trans ht.1,ht.2.trans hr.2⟩

lemma x_change (s : Model w a) (hl : l ∈ Span) (hr : r ∈ Span) :
    (Q a r).x = (Q a l).x + ∫ t in l..r, X a t := by
  change second (prim a .plus r) = second (prim a .plus l) + _
  rw [prim_change s _ hl hr,map_add,
    ← second.intervalIntegral_comp_comm (across (s.trace .plus).int hl hr)]
  simp only [component_x]

lemma z_change (s : Model w a) (hl : l ∈ Span) (hr : r ∈ Span) :
    (Q a r).z = (Q a l).z + ∫ t in l..r, Z a t := by
  change prim a .minus r 0 = prim a .minus l 0 + _
  rw [prim_change s _ hl hr,Arc.add_apply,← atMode_apply 0 (∫ t in l..r, component a .minus t),
    ← (atMode 0).intervalIntegral_comp_comm (across (s.trace .minus).int hl hr)]
  rfl

lemma t_change (s : Model w a) (hl : l ∈ Span) (hr : r ∈ Span) :
    (Q a r).t = (Q a l).t + ∫ t in l..r, T a t := by
  change second (prim a .minus r) = second (prim a .minus l) + _
  rw [prim_change s _ hl hr,map_add,
    ← second.intervalIntegral_comp_comm (across (s.trace .minus).int hl hr)]
  rfl

lemma Cell.Valid.df_eq (v : C.Valid) :
    (∫ t in C.l..C.h, fWeight t) = C.df := fWeight_integral v.left.2 v.hi
lemma Cell.Valid.dg_eq (_v : C.Valid) :
    (∫ t in C.l..C.h, gWeight t) = C.dg := gWeight_integral ..
lemma Cell.Valid.df_nn (v : C.Valid) : 0 ≤ C.df := by
  rw [← v.df_eq]
  exact intervalIntegral.integral_nonneg v.ord (fun t ht => fWeight_nn (v.mem ht).2)
lemma Cell.Valid.dg_nn (v : C.Valid) : 0 ≤ C.dg := by
  rw [← v.dg_eq]
  exact intervalIntegral.integral_nonneg v.ord (fun t ht => gWeight_nn (v.mem ht).2)
lemma Cell.Valid.width_nn (v : C.Valid) : 0 ≤ C.width := sub_nonneg.mpr v.ord

end Enclosure
end DelayedHopf
