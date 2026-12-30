module

public import HopfSolutions.Proof.EnclosureSource

/-! Real disk data. Each verification step connects two consecutive enclosures of the primitives. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Enclosure

open Arc EvenFlow


structure Disc where
  c : ℂ
  r : ℝ

def In (z : ℂ) (D : Disc) := ‖z-D.c‖ ≤ D.r

structure Frame where
  q : Quad Disc
  y : Disc
  b : Budget ℝ

def centers (q : Quad Disc) : Quad ℂ := ⟨q.f.c,q.x.c,q.z.c,q.t.c⟩
def radii (q : Quad Disc) : Quad ℝ := ⟨q.f.r,q.x.r,q.z.r,q.t.r⟩

structure InQuad (q : Quad ℂ) (P : Quad Disc) : Prop where
  f : In q.f P.f
  x : In q.x P.x
  z : In q.z P.z
  t : In q.t P.t

structure At (a : Fields) (r : ℝ) (K : Frame) : Prop where
  q : InQuad (Q a r) K.q
  y : In (a r).1 K.y
  b : Covers a r K.b

structure Cell where
  l : ℝ
  h : ℝ

namespace Cell
def width (C : Cell) := C.h-C.l
def mid (C : Cell) := (C.l+C.h)/2
def gap (C : Cell) := C.width/2
def df (C : Cell) := 3/2*(rho C.l^2-rho C.h^2)
def dg (C : Cell) := 3*(rho C.l-rho C.h)
structure Valid (C : Cell) : Prop where
  lo : 0 ≤ C.l
  ord : C.l ≤ C.h
  hi : C.h ≤ 1

lemma Valid.left {C : Cell} (v : C.Valid) : C.l ∈ Span := ⟨v.lo,v.ord.trans v.hi⟩
lemma Valid.right {C : Cell} (v : C.Valid) : C.h ∈ Span := ⟨v.lo.trans v.ord,v.hi⟩
lemma Valid.mem {C : Cell} (v : C.Valid) {r : ℝ} (hr : r ∈ Icc C.l C.h) : r ∈ Span :=
  ⟨v.lo.trans hr.1,hr.2.trans v.hi⟩
end Cell

structure Rates where
  x : Disc
  z : Disc
  t : Disc
  g : Disc
  mx : ℝ
  mz : ℝ
  mt : ℝ
  u : ℝ
  v : ℝ
  da : ℝ

def grow (D : Disc) (s : ℝ) : Disc := ⟨D.c,D.r+s⟩
def wide (C : Cell) (K : Frame) (D : Rates) : Frame :=
  ⟨⟨grow K.q.f D.da,grow K.q.x C.gap,grow K.q.z C.gap,grow K.q.t C.gap⟩,
   grow K.y (C.dg/2),
   ⟨K.b.a+D.da,K.b.b+C.gap,K.b.c+C.gap,K.b.d+C.gap,K.b.u+C.width/16,K.b.v+C.width/16⟩⟩

def update (s : ℝ) (P V N : Disc) :=
  ‖P.c+(s:ℂ)*V.c-N.c‖ + P.r + |s| *V.r ≤ N.r

structure Steps (C : Cell) (K N : Frame) (D : Rates) : Prop where
  f : update C.df K.q.f (wide C K D).y N.q.f
  x : update C.width K.q.x D.x N.q.x
  z : update C.width K.q.z D.z N.q.z
  t : update C.width K.q.t D.t N.q.t
  y : update (-C.dg) K.y D.g N.y
  a : K.b.a+D.da ≤ N.b.a
  b : K.b.b+C.width*(D.mx+D.x.r) ≤ N.b.b
  c : K.b.c+C.width*(D.mz+D.z.r) ≤ N.b.c
  d : K.b.d+C.width*(D.mt+D.t.r) ≤ N.b.d
  u : K.b.u+C.width*D.u ≤ N.b.u
  v : K.b.v+C.width*D.v ≤ N.b.v

structure Test (P : Disc) (C : Cell) (K : Frame) (D : Rates) : Prop where
  mx : ‖D.x.c‖ ≤ D.mx
  mz : ‖D.z.c‖ ≤ D.mz
  mt : ‖D.t.c‖ ≤ D.mt
  smallY : ‖K.y.c‖+(K.y.r+C.dg/2) < 7/4
  smallX : D.mx+D.x.r < 1/2
  smallZ : D.mz+D.z.r < 1/2
  smallT : D.mt+D.t.r < 1/2
  smallG : ‖D.g.c‖+D.g.r < 1/2
  smallU : D.u < 1/16
  smallV : D.v < 1/16
  costY : C.df*(‖K.y.c‖+(K.y.r+C.dg/2)) ≤ D.da
  x : let A := wide C K D
      ‖6*((3+(C.mid:ℂ))*D.x.c)-rx (centers A.q)‖ + rx (radii A.q) +
        (6*ex C.h A.b+2*A.b.u+A.b.v) + 6*C.gap*D.mx ≤ 6*(3+C.l)*D.x.r
  z : let A := wide C K D
      ‖6*(((C.mid:ℂ)-P.c)*D.z.c)-rz (centers A.q)‖ + rz (radii A.q) +
        6*ez C.h A.b + 6*(C.gap+P.r)*D.mz ≤ 6*1*D.z.r
  t : let A := wide C K D
      ‖6*(((C.mid:ℂ)+3*P.c)*D.t.c)-rt (centers A.q)‖ + rt (radii A.q) +
        (6*et C.h A.b+2*A.b.v+A.b.u) + 6*(C.gap+3*P.r)*D.mt ≤ 6*(3-C.h)*D.t.r
  g : let A := wide C K D
      ‖6*D.g.c-rg D.x.c D.z.c D.t.c‖ + rg D.x.r D.z.r D.t.r + 6*eg C.h A.b ≤ 6*D.g.r
  u : let A := wide C K D
      6*ex C.h A.b+2*A.b.b+8*A.b.u+A.b.d+4*A.b.v ≤ 6*(15+C.l)*D.u
  v : let A := wide C K D
      6*et C.h A.b+2*A.b.d+8*A.b.v+A.b.b+4*A.b.u ≤ 6*(15-C.h)*D.v

end Enclosure
end DelayedHopf
