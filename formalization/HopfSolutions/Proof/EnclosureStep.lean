module

public import HopfSolutions.Proof.EnclosureAdvance

/-! One certified cell preserves all enclosures while the provisional bounds hold. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Enclosure

open Arc EvenFlow


variable {w : ℂ} {a : Fields} {C : Cell} {P : Disc} {K N : Frame} {D : Rates}

lemma Test.step (t : Test P C K D) (e : Steps C K N D)
    (s : Model w a) (hP : In w⁻¹ P) (v : C.Valid) (p : Past w a C.h) (hk : At a C.l K) :
    At a C.h N := by
  have h (y : ℝ) (hy : y ∈ Icc C.l C.h) : Within w a y D :=
    t.within s hP v hy (p.mono hy.2) hk
  have h0 := h C.l ⟨le_rfl,v.ord⟩
  have hy (y : ℝ) (hv : y ∈ Icc C.l C.h) :
      In (a y).1 (wide C K D).y := y_wide s v hv (p.mono hv.2) hk
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · exact advance e.f hk.q.f (f_change s v.left v.right v.ord) (weighted_disc v fWeight_on
      (fun _ ht => fWeight_nn ht.2) s.cont.fst v.df_eq hy)
  · exact advance e.x hk.q.x (x_change s v.left v.right)
      (plain_disc v s.X_cont (fun y hv => (h y hv).x))
  · exact advance e.z hk.q.z (z_change s v.left v.right)
      (plain_disc v s.Z_cont (fun y hv => (h y hv).z))
  · exact advance e.t hk.q.t (t_change s v.left v.right)
      (plain_disc v s.T_cont (fun y hv => (h y hv).t))
  · have hc := y_change s v.left v.right
    rw [sub_eq_add_neg] at hc
    apply advance e.y hk.y hc
    exact neg_disc (weighted_disc v gWeight_on (fun _ ht => gWeight_nn ht.2)
      (G_cont s.zone 1 0 s.cont) v.dg_eq (fun y hv => (h y hv).g))
  have hp := (norm_nonneg _).trans (hy C.l ⟨le_rfl,v.ord⟩).norm
  have hY := pay_y s v ⟨v.ord,le_rfl⟩ hk.b hp
    (fun _ ht => (hy _ (Ioo_subset_Icc_self ht)).norm) t.costY
  refine pay_rest s v ⟨v.ord,le_rfl⟩ hk.b (hY.trans e.a)
    ((norm_nonneg _).trans (h0.x.bound t.mx)) ((norm_nonneg _).trans (h0.z.bound t.mz))
    ((norm_nonneg _).trans (h0.t.bound t.mt)) ((norm_nonneg _).trans h0.u)
    ((norm_nonneg _).trans h0.v) ?_ e.b e.c e.d e.u e.v
  intro y hv
  have H := h y (Ioo_subset_Icc_self hv)
  exact ⟨H.x.bound t.mx,H.z.bound t.mz,H.t.bound t.mt,H.u,H.v⟩

end Enclosure
end DelayedHopf
