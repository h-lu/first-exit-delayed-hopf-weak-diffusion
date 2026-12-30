module

public import HopfSolutions.Proof.EnclosureHistory

/-! Errors in the two right sides after the constant kernel is extracted. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Enclosure

open Arc EvenFlow


structure Budget (R : Type) where
  a : R
  b : R
  c : R
  d : R
  u : R
  v : R

structure Covers (a : Fields) (x : ℝ) (L : Budget ℝ) : Prop where
  plus : Stock (component a .plus) x L.a L.b L.u
  minus : Stock (component a .minus) x L.c L.d L.v

def ex (h : ℝ) (L : Budget ℝ) :=
  0.089*h + er h L.a L.b L.u + er h L.c L.d L.v / 2
def et (h : ℝ) (L : Budget ℝ) :=
  0.089*h/2 + er h L.c L.d L.v + er h L.a L.b L.u / 2
def ez (h : ℝ) (L : Budget ℝ) :=
  0.020*h/2 + ec h L.c L.d L.v + ec h L.a L.b L.u / 2

def mainTerm (a : Fields) (i : Side) (x : ℝ) :=
  mul kernel0 (prim a i x) + (1/2:ℂ) • mul kernel0 (prim a i.other x)

variable {w : ℂ} {a : Fields} {h x : ℝ} {L : Budget ℝ}

lemma main_shape (s : Model w a) (i : Side) (hx : x ∈ Span) :
    Shape 0 (mainTerm a i x) := by
  have hk : Shape 0 kernel0 := ((shape_e.conv shape_e).relabel (by decide : (1+1:ℤ)%2 = 0%2)).scale _
  exact (hk.conv (prim_shape s i hx)).add ((hk.conv (prim_shape s i.other hx)).scale _)

lemma main_mirror (s : Model w a) (i : Side) (hx : x ∈ Span) :
    Mirror (EvenFlow.drive false w 1 0 a i x - mainTerm a i x) :=
  ((drive_shape s.zone 1 0 s.cont s.shapes i hx).sub (main_shape s i hx)).sym

lemma plus_error (s : Model w a) (hx : x ∈ Span) (hh : x ≤ h) (C : Covers a x L) :
    ‖off (EvenFlow.drive false w 1 0 a .plus x - mainTerm a .plus x)‖ ≤ ex h L := by
  have H := ((k_bound s.zone .plus .minus hx hh).add
    (history_error s.zone s.unitary .plus .minus (s.trace .plus) hx hh C.plus)).add
      (history_error s.zone s.unitary .plus .plus (s.trace .minus) hx hh C.minus).half
  apply le_trans _ H.rest
  apply le_of_eq
  congr 2
  simp only [EvenFlow.drive,source,charge,Side.other,kernelAt,Bool.false_eq_true,ite_false,
    one_smul,zero_div,zero_smul,add_zero,mainTerm,prim,start,map_add,
    mul_comm' kernel0 (atom 0),mul_zero_atom,zero_add,smul_sub]
  abel

lemma minus_error (s : Model w a) (hx : x ∈ Span) (hh : x ≤ h) (C : Covers a x L) :
    PairBound (EvenFlow.drive false w 1 0 a .minus x - mainTerm a .minus x) (ez h L) (et h L) := by
  have H := ((k_bound s.zone .minus .minus hx hh).half.add
    (history_error s.zone s.unitary .plus .minus (s.trace .minus) hx hh C.minus)).add
      (history_error s.zone s.unitary .minus .minus (s.trace .plus) hx hh C.plus).half
  refine Eq.mp (congrArg (fun u => PairBound u (ez h L) (et h L)) ?_) H
  simp only [EvenFlow.drive,source,charge,Side.other,kernelAt,Bool.false_eq_true,ite_false,
    zero_smul,mainTerm,prim,start,map_add,mul_comm' kernel0 (atom 0),mul_zero_atom,
    zero_add,smul_sub,smul_add]
  abel

end Enclosure
end DelayedHopf
