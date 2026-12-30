module

public import HopfSolutions.Proof.EvenFields

/-! Picard map for the even equations, with the singular component integrated separately. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace EvenFlow

open Arc


def charge (h k : ℂ) : Side → ℂ
  | .plus => h
  | .minus => k

def kernelAt (d : Bool) (w : ℂ) (i j : Side) := if d then Kd w i j else K w i j

def source (d : Bool) (w h k : ℂ) (i : Side) (x : ℝ) :=
  charge h k i • kernelAt d w .plus .minus x +
    (charge h k i.other/2) • kernelAt d w i i x

def drive (d : Bool) (w h k : ℂ) (a : Fields) (i : Side) (x : ℝ) :=
  source d w h k i x + history d w .plus .minus (component a i) x +
    (1/2:ℂ) • history d w i i (component a i.other) x

def G (w h k : ℂ) (a : Fields) (x : ℝ) :=
  (drive true w h k a .plus x + mul kernel0 ((a x).2.1+(1/2:ℂ) • (a x).2.2)) 0

def init (h k : ℂ) := -(2/3*h+1/3*k)

def next (w h k : ℂ) (a : Fields) : Fields := fun x =>
  (init h k - integrate (G w h k a) x,
    R (drive false w h k a .plus x - (x:ℂ) • (a x).2.1),
    centerFac w x • center (drive false w h k a .minus x) +
      w • R (drive false w h k a .minus x - (x:ℂ) • (a x).2.2))

variable {w : ℂ} {a : Fields} {x : ℝ}

lemma kernelAt_cont (d : Bool) (hw : w ∈ zone) (i j : Side) :
    ContinuousOn (kernelAt d w i j) Span := by
  cases d
  · exact K_cont hw i j
  exact Kd_cont hw i j

lemma source_cont (d : Bool) (hw : w ∈ zone) (h k : ℂ) (i : Side) :
    ContinuousOn (source d w h k i) Span :=
  ((continuousOn_const (c := charge h k i)).smul (kernelAt_cont d hw .plus .minus)).add
    ((continuousOn_const (c := charge h k i.other/2)).smul (kernelAt_cont d hw i i))

lemma drive_cont (d : Bool) (hw : w ∈ zone) (h k : ℂ) (ha : ContinuousOn a Span) (i : Side) :
    ContinuousOn (drive d w h k a i) Span :=
  ((source_cont d hw h k i).add (history_cont d hw .plus .minus (component_input ha i))).add
    ((continuousOn_const (c := (1/2:ℂ))).smul (history_cont d hw i i (component_input ha i.other)))

lemma G_cont (hw : w ∈ zone) (h k : ℂ) (ha : ContinuousOn a Span) :
    ContinuousOn (G w h k a) Span :=
  (atMode 0).continuous.comp_continuousOn ((drive_cont true hw h k ha .plus).add
    ((mul kernel0).continuous.comp_continuousOn
      (ha.snd.fst.add ((continuousOn_const (c := (1/2:ℂ))).smul ha.snd.snd))))

lemma next_cont (hw : w ∈ zone) (h k : ℂ) (ha : ContinuousOn a Span) :
    ContinuousOn (next w h k a) Span := by
  have hg := integrate_cont (G_cont hw h k ha)
  have hu := drive_cont false hw h k ha .plus
  have hv := drive_cont false hw h k ha .minus
  have ht : ContinuousOn Complex.ofReal Span := Complex.continuous_ofReal.continuousOn
  exact ((continuousOn_const (c := init h k)).sub hg).prodMk
    ((R.continuous.comp_continuousOn (hu.sub (ht.smul ha.snd.fst))).prodMk
      (((centerFac_cont hw).smul (center.continuous.comp_continuousOn hv)).add
        ((continuousOn_const (c := w)).smul
          (R.continuous.comp_continuousOn (hv.sub (ht.smul ha.snd.snd))))))

lemma drive_shape (hw : w ∈ zone) (h k : ℂ) (ha : ContinuousOn a Span)
    (hs : Shapes a) (i : Side) (hx : x ∈ Span) : Shape 0 (drive false w h k a i x) :=
  ((((kernel_shape hw .plus .minus (disk_unit hx)).scale (charge h k i)).add
    ((kernel_shape hw i i (disk_unit hx)).scale (charge h k i.other/2))).add
    (history_shape hw .plus .minus (component_input ha i) hx (fun _ => component_shape hs i))).add
      ((history_shape hw i i (component_input ha i.other) hx
        (fun _ => component_shape hs i.other)).scale (1/2:ℂ))

lemma next_shapes (hw : w ∈ zone) (h k : ℂ) (ha : ContinuousOn a Span) (hs : Shapes a) :
    Shapes (next w h k a) := by
  intro x hx
  have ht := hs x hx
  have hu := drive_shape hw h k ha hs .plus hx
  have hv := drive_shape hw h k ha hs .minus hx
  exact ⟨R_shape (hu.sub (ht.1.scale _)),R_zero _,((center_shape _).scale _).add
    ((R_shape (hv.sub (ht.2.2.scale _))).scale _)⟩

end EvenFlow
end DelayedHopf
