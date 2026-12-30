module

public import HopfSolutions.Proof.ExactUpdates

/-! Clearing the common denominator in the kernel and boundary error estimates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Enclosure.Cert

open EvenFlow


def x4 (i : ℕ) (L : Budget ℤ) :=
  tick i * (356*S + 388*L.a + 500*(L.b+L.u) + 194*L.c + 250*(L.d+L.v))
def t4 (i : ℕ) (L : Budget ℤ) :=
  tick i * (178*S + 388*L.c + 500*(L.d+L.v) + 194*L.a + 250*(L.b+L.u))
def z4 (i : ℕ) (L : Budget ℤ) :=
  tick i * (40*S + 112*L.c + 194*(L.d+L.v) + 56*L.a + 97*(L.b+L.u))
def g4 (i : ℕ) (L : Budget ℤ) :=
  112*S + 112*L.a + 56*L.c + 224*(L.b+L.u) + 112*(L.d+L.v) + 196*tick i

lemma x4_eq (i : ℕ) (L : Budget ℤ) :
    quad (x4 i L) = 4000*ex (cell i).h (budget L) := by
  simp only [x4,quad_mul,lin_add,lin_mul,lin_S,tick_right,ex,er,budget]
  push_cast; ring

lemma t4_eq (i : ℕ) (L : Budget ℤ) :
    quad (t4 i L) = 4000*et (cell i).h (budget L) := by
  simp only [t4,quad_mul,lin_add,lin_mul,lin_S,tick_right,et,er,budget]
  push_cast; ring

lemma z4_eq (i : ℕ) (L : Budget ℤ) :
    quad (z4 i L) = 4000*ez (cell i).h (budget L) := by
  simp only [z4,quad_mul,lin_add,lin_mul,lin_S,tick_right,ez,ec,budget]
  push_cast; ring

lemma g4_eq (i : ℕ) (L : Budget ℤ) :
    lin (g4 i L) = 4000*eg (cell i).h (budget L) := by
  simp only [g4,lin_add,lin_mul,lin_S,tick_right,eg,budget]
  push_cast; ring

def checkU (i : ℕ) (L : Budget ℤ) (d : Stage) :=
  leI (6*x4 i L + 4000*(S*(2*L.b+8*L.u+L.d+4*L.v)))
     (24000*((15*S+tick (i+1))*d.u))

def checkV (i : ℕ) (L : Budget ℤ) (d : Stage) :=
  leI (6*t4 i L + 4000*(S*(2*L.d+8*L.v+L.b+4*L.u)))
     (24000*((15*S-tick i)*d.v))

lemma checkU_ok {i : ℕ} {L : Budget ℤ} {d : Stage} (h : checkU i L d = true) :
    6*ex (cell i).h (budget L)+2*(budget L).b+8*(budget L).u+(budget L).d+4*(budget L).v ≤
      6*(15+(cell i).l)*d.read.u := by
  have he := le_quad h
  rw [quad_add,quad_scale,x4_eq,quad_scale,quad_S,quad_scale,quad_mul] at he
  simp only [lin_add,lin_mul,lin_S,tick_left] at he
  push_cast at he
  dsimp only [budget,Stage.read] at he ⊢
  linarith only [he]

lemma checkV_ok {i : ℕ} {L : Budget ℤ} {d : Stage} (h : checkV i L d = true) :
    6*et (cell i).h (budget L)+2*(budget L).d+8*(budget L).v+(budget L).b+4*(budget L).u ≤
      6*(15-(cell i).h)*d.read.v := by
  have he := le_quad h
  rw [quad_add,quad_scale,t4_eq,quad_scale,quad_S,quad_scale,quad_mul] at he
  simp only [lin_sub,lin_add,lin_mul,lin_S,tick_right] at he
  push_cast at he
  dsimp only [budget,Stage.read] at he ⊢
  linarith only [he]

end Enclosure.Cert
end DelayedHopf
