module

public import HopfSolutions.Proof.ExactTime

/-! Integer witnesses for the centers, radii, cumulative budgets and cell rates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Enclosure.Cert

open EvenFlow


structure Box where
  c : GI
  r : ℤ

def Box.read (d : Box) : Disc := ⟨d.c.val,lin d.r⟩

structure Knot where
  q : Quad Box
  y : Box
  b : Budget ℤ

structure Stage where
  x : Box
  z : Box
  t : Box
  g : Box
  mx : ℤ
  mz : ℤ
  mt : ℤ
  my : ℤ
  mg : ℤ
  u : ℤ
  v : ℤ
  da : ℤ

def budget (L : Budget ℤ) : Budget ℝ := ⟨lin L.a,lin L.b,lin L.c,lin L.d,lin L.u,lin L.v⟩
def Knot.read (k : Knot) : Frame :=
  ⟨⟨k.q.f.read,k.q.x.read,k.q.z.read,k.q.t.read⟩,k.y.read,budget k.b⟩
def Stage.read (d : Stage) : Rates :=
  ⟨d.x.read,d.z.read,d.t.read,d.g.read,lin d.mx,lin d.mz,lin d.mt,lin d.u,lin d.v,lin d.da⟩

def pad (p : Box) (v : ℤ) : Box := ⟨p.c,p.r+v⟩
def enlarged (i : ℕ) (k : Knot) (d : Stage) : Knot :=
  ⟨⟨pad k.q.f d.da,pad k.q.x (delta i),pad k.q.z (delta i),pad k.q.t (delta i)⟩,
    pad k.y dg2,⟨k.b.a+d.da,k.b.b+delta i,k.b.c+delta i,k.b.d+delta i,k.b.u+d16 i,k.b.v+d16 i⟩⟩

lemma enlarged_eq (i : ℕ) (k : Knot) (d : Stage) :
    (enlarged i k d).read = wide (cell i) k.read d.read := by
  simp only [Knot.read,enlarged,pad,Box.read,budget,lin_add,delta_eq,d16_eq,dg2_eq i]
  rfl

def initialK : Knot :=
  ⟨⟨⟨⟨S,0⟩,0⟩,⟨⟨0,0⟩,0⟩,⟨⟨0,0⟩,0⟩,⟨⟨0,0⟩,0⟩⟩,⟨⟨-5368709120,0⟩,0⟩,⟨0,0,0,0,0,0⟩⟩

lemma initial_eq : initialK.read = origin := by
  have h : (GI.mk (-5368709120) 0).val = -(2/3:ℂ) := by
    apply Complex.ext <;> norm_num [GI.val,lin]
  have h0 : (GI.mk 0 0).val = 0 := by apply Complex.ext <;> norm_num [GI.val,lin]
  have h1 : (GI.mk S 0).val = 1 := by apply Complex.ext <;> norm_num [GI.val,lin,S]
  simp only [Knot.read,initialK,Box.read,budget,h,h0,h1,lin_zero]
  rfl

def finishCheck (k : Knot) := ltI (25*(k.y.c.re+k.y.r)) (-(2*S))
lemma final_lt {k : Knot} (h : finishCheck k = true) :
    k.read.y.c.re + k.read.y.r < -(2/25) := by
  have he := lt_lin h
  change lin k.y.c.re + lin k.y.r < -(2/25)
  norm_num only [lin_neg,lin_mul,lin_S,lin_add,Int.cast_ofNat] at he
  linarith

end Enclosure.Cert
end DelayedHopf
