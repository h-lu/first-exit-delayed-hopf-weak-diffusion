module

public import HopfSolutions.Proof.EnclosureIncrement

/-! Growth of the cumulative bounds and uniform control of partial cell integrals. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Enclosure

open Arc EvenFlow


variable {w : ℂ} {a : Fields} {C : Cell} {r M U : ℝ} {P : Disc} {K N : Budget ℝ}

lemma partial_weight {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {k : ℝ → ℝ} (v : C.Valid) (hr : r ∈ Icc C.l C.h)
    (hk : IntegrableOn k Span) (hn : ∀ t ∈ Span, 0 ≤ k t) (hp : 0 ≤ M)
    (hb : ∀ t ∈ Ioo C.l r, ‖f t‖ ≤ k t * M) :
    ‖∫ t in C.l..r, f t‖ ≤ (∫ t in C.l..C.h, k t) * M := by
  apply (int_bound_open hr.1 ((across hk v.left (v.mem hr)).mul_const M) hb).trans
  rw [intervalIntegral.integral_mul_const]
  apply mul_le_mul_of_nonneg_right _ hp
  exact intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
    ((ae_restrict_mem measurableSet_Ioc).mono (fun t ht => hn t (v.mem (Ioc_subset_Icc_self ht))))
    (across hk v.left v.right)

lemma partial_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (_v : C.Valid) (hr : r ∈ Icc C.l C.h) (hp : 0 ≤ M)
    (hb : ∀ t ∈ Ioo C.l r, ‖f t‖ ≤ M) :
    ‖∫ t in C.l..r, f t‖ ≤ C.width*M := by
  apply (int_bound_open hr.1 (intervalIntegrable_const (c := M)) hb).trans
  rw [intervalIntegral.integral_const,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (sub_le_sub hr.2 le_rfl) hp

lemma paid {E : Type} [NormedAddCommGroup E] {f : ℝ → E} {A : ℝ}
    (v : C.Valid) (hr : r ∈ Icc C.l C.h) (hi : IntegrableOn f Span)
    (old : (∫ t in (0:ℝ)..C.l, ‖f t‖) ≤ A)
    (new : ‖∫ t in C.l..r, ‖f t‖‖ ≤ U) :
    (∫ t in (0:ℝ)..r, ‖f t‖) ≤ A+U := by
  rw [sum_int hi.norm v.left (v.mem hr)]
  apply add_le_add old
  exact (le_abs_self _).trans new

lemma paid_const {E : Type} [NormedAddCommGroup E] {f : ℝ → E} {A : ℝ}
    (v : C.Valid) (hr : r ∈ Icc C.l C.h) (hi : IntegrableOn f Span)
    (old : (∫ t in (0:ℝ)..C.l, ‖f t‖) ≤ A)
    (hp : 0 ≤ M) (hb : ∀ t ∈ Ioo C.l r, ‖f t‖ ≤ M) :
    (∫ t in (0:ℝ)..r, ‖f t‖) ≤ A+C.width*M := by
  apply paid v hr hi old
  apply partial_const v hr hp
  intro t ht; rw [norm_norm]; exact hb t ht

lemma Cell.Valid.inner (v : C.Valid) (hr : r ∈ Icc C.l C.h) {t : ℝ} (ht : t ∈ Ioo C.l r) :
    t ∈ Span := v.mem ⟨ht.1.le,ht.2.le.trans hr.2⟩

lemma pay_y (s : Model w a) (v : C.Valid) (hr : r ∈ Icc C.l C.h)
    (old : Covers a C.l K) (hp : 0 ≤ M) (hb : ∀ t ∈ Ioo C.l r, ‖(a t).1‖ ≤ M)
    (hM : C.df*M ≤ U) : (∫ t in (0:ℝ)..r, ‖component a .plus t 0‖) ≤ K.a+U := by
  apply paid v hr ((s.trace .plus).map (atMode 0)) old.plus.cen
  apply le_trans _ hM
  rw [← v.df_eq]
  apply partial_weight v hr fWeight_on (fun _ ht => fWeight_nn ht.2) hp
  intro t ht
  have hm := v.inner hr ht
  rw [norm_norm,atMode_apply,component_center s.shapes hm,norm_smul,Real.norm_of_nonneg (fWeight_nn hm.2)]
  exact mul_le_mul_of_nonneg_left (hb t ht) (fWeight_nn hm.2)

lemma pay_rest {x z t u v' : ℝ} (s : Model w a) (v : C.Valid) (hr : r ∈ Icc C.l C.h)
    (old : Covers a C.l K) (hy : (∫ y in (0:ℝ)..r, ‖component a .plus y 0‖) ≤ N.a)
    (hx : 0 ≤ x) (hz : 0 ≤ z) (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v')
    (hb : ∀ y ∈ Ioo C.l r, ‖X a y‖ ≤ x ∧ ‖Z a y‖ ≤ z ∧ ‖T a y‖ ≤ t ∧
      UH a y ≤ u ∧ VH a y ≤ v')
    (bx : K.b+C.width*x ≤ N.b) (bz : K.c+C.width*z ≤ N.c) (bt : K.d+C.width*t ≤ N.d)
    (bu : K.u+C.width*u ≤ N.u) (bv : K.v+C.width*v' ≤ N.v) :
    Covers a r N := by
  have hp := s.trace .plus
  have hm := s.trace .minus
  refine ⟨⟨hy,le_trans ?_ bx,le_trans ?_ bu⟩,⟨le_trans ?_ bz,le_trans ?_ bt,le_trans ?_ bv⟩⟩
  · apply paid_const v hr (hp.map second) old.plus.two hx
    intro y h; rw [component_x]; exact (hb y h).1
  · apply paid_const v hr (hp.map tail) old.plus.high hu
    intro y h; rw [component_tail]; exact (hb y h).2.2.2.1
  · exact paid_const v hr (hm.map (atMode 0)) old.minus.cen hz (fun y h => (hb y h).2.1)
  · exact paid_const v hr (hm.map second) old.minus.two ht (fun y h => (hb y h).2.2.1)
  exact paid_const v hr (hm.map tail) old.minus.high hv (fun y h => (hb y h).2.2.2.2)

end Enclosure
end DelayedHopf
