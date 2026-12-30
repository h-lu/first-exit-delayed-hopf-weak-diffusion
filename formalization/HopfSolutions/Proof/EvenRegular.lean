module

public import HopfSolutions.Proof.EvenContraction

/-! Holomorphic dependence of the even iterations, uniformly up to the endpoint. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace EvenFlow

open Arc


variable {F : ℂ → Fields} {h k : ℂ} {x B D : ℝ}

structure Family (F : ℂ → Fields) (D : ℝ) : Prop where
  nn : 0 ≤ D
  cont : ∀ w ∈ zone, ContinuousOn (F w) Span
  size : ∀ w ∈ zone, Size D (F w)
  shapes : ∀ w ∈ zone, Shapes (F w)
  param : ∀ x ∈ Span, DifferentiableOn ℂ (fun w => F w x) zone

lemma Family.history_diff (f : Family F D) (d : Bool) (i j l : Side) (hx : x ∈ Span) :
    DifferentiableOn ℂ (fun w => history d w i j (component (F w) l) x) zone := by
  have hD := f.nn
  have hw := W_pos 1
  apply history_param (V := fun w => component (F w) l) d i j hx
    (fun w hw => component_cont (f.cont w hw) l) _
    (by positivity : 0 ≤ 2*D*W 1)
  · intro w hw y hy
    exact ((f.size w hw).component hD l y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (W_mon hy.2.le le_rfl) (by positivity)) (fWeight_nn hy.2.le))
  intro y hy
  have hp := f.param y (Ico_subset_Icc_self hy)
  cases l
  · exact ((hp.fst.smul (differentiableOn_const (c := atom 0))).const_smul
      (fWeight y)).add hp.snd.fst
  exact hp.snd.snd

lemma kernelAt_param (d : Bool) (i j : Side) (hx : x ∈ Span) :
    DifferentiableOn ℂ (fun w => kernelAt d w i j x) zone := by
  cases d
  · exact kernel_param i j (disk_unit hx)
  exact kernelD_param i j (disk_unit hx)

lemma Family.drive_diff (f : Family F D) (d : Bool) (h k : ℂ) (i : Side) (hx : x ∈ Span) :
    DifferentiableOn ℂ (fun w => drive d w h k (F w) i x) zone :=
  ((((kernelAt_param d .plus .minus hx).const_smul (charge h k i)).add
    ((kernelAt_param d i i hx).const_smul (charge h k i.other/2))).add
      (f.history_diff d .plus .minus i hx)).add
        ((f.history_diff d i i i.other hx).const_smul (1/2:ℂ))

lemma Family.G_diff (f : Family F D) (h k : ℂ) (hx : x ∈ Span) :
    DifferentiableOn ℂ (fun w => G w h k (F w) x) zone :=
  (atMode 0).comp_differentiableOn ((f.drive_diff true h k .plus hx).add
    ((mul kernel0).comp_differentiableOn
      ((f.param x hx).snd.fst.add ((f.param x hx).snd.snd.const_smul (1/2:ℂ)))))

lemma Family.next_diff (f : Family F D) (b : Budget h k B) (hx : x ∈ Span) :
    DifferentiableOn ℂ (fun w => next w h k (F w) x) zone := by
  have hD := f.nn
  have hB := b.nn
  have hg := integrate_param (f := fun w => G w h k (F w)) (B := (3*B+26*D)*W 1) hx
    (fun w hw => G_cont hw h k (f.cont w hw)) (fun _ ht => f.G_diff h k ht)
    (fun w hw _ ht => ((f.size w hw).G_bound hD hw b ht).trans
      (mul_le_mul_of_nonneg_left (W_mon ht.2 le_rfl) (by positivity)))
  have hu := f.drive_diff false h k .plus hx
  have hv := f.drive_diff false h k .minus hx
  have hp := f.param x hx
  exact ((differentiableOn_const (c := init h k)).sub hg).prodMk
    ((R.comp_differentiableOn (hu.sub (hp.snd.fst.const_smul (x:ℂ)))).prodMk
      (((centerFac_param hx).smul (center.comp_differentiableOn hv)).add
        (differentiableOn_id.smul
          (R.comp_differentiableOn (hv.sub (hp.snd.snd.const_smul (x:ℂ)))))))

lemma Family.advance (f : Family F (24*B)) (b : Budget h k B) :
    Family (fun w => next w h k (F w)) (24*B) := by
  refine ⟨f.nn,fun w hw => next_cont hw h k (f.cont w hw),
    fun w hw => size_mono ((f.size w hw).next_size f.nn hw b) ?_,
    fun w hw => next_shapes hw h k (f.cont w hw) (f.shapes w hw),
    fun _ hx => f.next_diff b hx⟩
  exact le_of_eq (by ring)

lemma zero_shape : Shape 0 0 :=
  ⟨fun _ => rfl,fun _ _ => rfl⟩

lemma zero_family (hd : 0 ≤ D) : Family (fun _ => 0) D :=
  ⟨hd,fun _ _ => continuousOn_const,fun _ _ => size_mono size_zero hd,
    fun _ _ _ _ => ⟨zero_shape,rfl,zero_shape⟩,fun _ _ => differentiableOn_const (0 : Values)⟩

end EvenFlow
end DelayedHopf
