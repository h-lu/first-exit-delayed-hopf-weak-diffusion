module

public import HopfSolutions.Proof.EnclosureBudget

/-! Covering a partial cell from bounds valid strictly before the current time. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Enclosure

open Arc EvenFlow


variable {w : ℂ} {a : Fields} {C : Cell} {r : ℝ} {P : Disc} {K : Frame} {D : Rates}

lemma In.grow_add {u z δ : ℂ} {d : ℝ} (hu : In u P)
    (he : z = u + δ) (hd : ‖δ‖ ≤ d) : In z (grow P d) := by
  show ‖z-P.c‖ ≤ P.r+d
  rw [he,add_sub_right_comm]
  exact (norm_add_le ..).trans (add_le_add hu hd)

lemma y_wide (s : Model w a) (v : C.Valid) (hr : r ∈ Icc C.l C.h)
    (p : Past w a r) (hk : At a C.l K) : In (a r).1 (grow K.y (C.dg/2)) := by
  have hc := y_change s v.left (v.mem hr)
  rw [sub_eq_add_neg] at hc
  apply hk.y.grow_add hc
  rw [norm_neg,← v.dg_eq,div_eq_mul_one_div]
  apply partial_weight v hr gWeight_on (fun _ ht => gWeight_nn ht.2) (by norm_num)
  intro t ht
  have hm := v.inner hr ht
  rw [norm_smul,Real.norm_of_nonneg (gWeight_nn hm.2)]
  exact mul_le_mul_of_nonneg_left (p t ⟨hm.1,ht.2⟩).g (gWeight_nn hm.2)

lemma Test.wide_at (t : Test P C K D) (s : Model w a) (v : C.Valid) (hr : r ∈ Icc C.l C.h)
    (p : Past w a r) (hk : At a C.l K) : At a r (wide C K D) := by
  have hm := v.mem hr
  have hy : ∀ y ∈ Ioo C.l r, ‖(a y).1‖ ≤ ‖K.y.c‖+(K.y.r+C.dg/2) :=
    fun _ ht => (y_wide s v ⟨ht.1.le,ht.2.le.trans hr.2⟩ (p.mono ht.2.le) hk).norm
  have hp : 0 ≤ ‖K.y.c‖+(K.y.r+C.dg/2) :=
    add_nonneg (norm_nonneg _) (add_nonneg hk.y.nn (div_nonneg v.dg_nn (by norm_num)))
  have hb : ∀ y ∈ Ioo C.l r, Boot w a y := fun y h => p y ⟨v.lo.trans h.1.le,h.2⟩
  have he : C.width*(1/2) = C.gap := by unfold Cell.gap; ring
  refine ⟨⟨?_,?_,?_,?_⟩,y_wide s v hr p hk,?_⟩
  · apply hk.q.f.grow_add (f_change s v.left hm hr.1)
    apply le_trans _ t.costY
    rw [← v.df_eq]
    apply partial_weight v hr fWeight_on (fun _ ht => fWeight_nn ht.2) hp
    intro y ht
    have hf := fWeight_nn (v.inner hr ht).2
    rw [norm_smul,Real.norm_of_nonneg hf]
    exact mul_le_mul_of_nonneg_left (hy y ht) hf
  · apply hk.q.x.grow_add (x_change s v.left hm)
    rw [← he]
    exact partial_const v hr (by norm_num) (fun y h => (hb y h).x)
  · apply hk.q.z.grow_add (z_change s v.left hm)
    rw [← he]
    exact partial_const v hr (by norm_num) (fun y h => (hb y h).z)
  · apply hk.q.t.grow_add (t_change s v.left hm)
    rw [← he]
    exact partial_const v hr (by norm_num) (fun y h => (hb y h).t)
  apply pay_rest (x := 1/2) (z := 1/2) (t := 1/2) (u := 1/16) (v' := 1/16)
    s v hr hk.b (pay_y s v hr hk.b hp hy t.costY)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun y h => ⟨(hb y h).x,(hb y h).z,(hb y h).t,(hb y h).u,(hb y h).v⟩)
    <;> simp only [wide,he] <;> linarith

lemma Test.within (t : Test P C K D) (s : Model w a) (hP : In w⁻¹ P)
    (v : C.Valid) (hr : r ∈ Icc C.l C.h) (p : Past w a r) (hk : At a C.l K) :
    Within w a r D := t.rates s hP v hr p (t.wide_at s v hr p hk)

end Enclosure
end DelayedHopf
