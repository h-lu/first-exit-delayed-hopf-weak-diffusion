module

public import HopfSolutions.Proof.ExactData

/-! Checking propagation and cumulative bounds without division or square roots. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Enclosure.Cert

open EvenFlow


open GI

def move (s : ℤ) (p v n : Box) :=
  check (add (GI.times S (sub p.c n.c)) (GI.times s v.c))
    (S*(n.r-p.r)-|s| * v.r)

lemma move_ok {s : ℤ} {p v n : Box} (h : move s p v n = true) :
    update (lin s) p.read v.read n.read := by
  have he := check_quad h
  rw [val2_add,val2_S,val_sub,val2_times,quad_sub,quad_S,lin_sub,quad_mul,lin_abs,
    sub_add_eq_add_sub] at he
  unfold update Box.read
  dsimp only
  linarith

def accumulate (i : ℕ) (x y z : ℤ) := leI (step i*y) (S*(z-x))

lemma accumulate_ok {i : ℕ} {x y z : ℤ} (h : accumulate i x y z = true) :
    lin x+(cell i).width*lin y ≤ lin z := by
  have he := le_quad h
  rw [quad_mul,step_eq,quad_S,lin_sub] at he
  linarith

def advances (i : ℕ) (k n : Knot) (d : Stage) :=
  move (df i) k.q.f (pad k.y dg2) n.q.f &&
  move (step i) k.q.x d.x n.q.x &&
  move (step i) k.q.z d.z n.q.z &&
  move (step i) k.q.t d.t n.q.t &&
  move (-dg) k.y d.g n.y &&
  leI (k.b.a+d.da) n.b.a &&
  accumulate i k.b.b (d.mx+d.x.r) n.b.b &&
  accumulate i k.b.c (d.mz+d.z.r) n.b.c &&
  accumulate i k.b.d (d.mt+d.t.r) n.b.d &&
  accumulate i k.b.u d.u n.b.u &&
  accumulate i k.b.v d.v n.b.v

lemma advances_ok {i : ℕ} {k n : Knot} {d : Stage} (h : advances i k n d = true) :
    Steps (cell i) k.read n.read d.read := by
  simp only [advances,Bool.and_eq_true_iff,and_assoc] at h
  obtain ⟨hf,hx,hz,ht,hy,ha,hb,hc,hd,hu,hv⟩ := h
  constructor
  · have he := move_ok hf
    rw [df_eq] at he
    have hw : (pad k.y dg2).read = (wide (cell i) k.read d.read).y :=
      congrArg Frame.y (enlarged_eq i k d)
    rw [hw] at he
    exact he
  · have he := move_ok hx; rw [step_eq] at he; exact he
  · have he := move_ok hz; rw [step_eq] at he; exact he
  · have he := move_ok ht; rw [step_eq] at he; exact he
  · have he := move_ok hy; rw [lin_neg,dg_eq i] at he; exact he
  · have he := le_lin ha; rw [lin_add] at he; exact he
  · have he := accumulate_ok hb; rw [lin_add] at he; exact he
  · have he := accumulate_ok hc; rw [lin_add] at he; exact he
  · have he := accumulate_ok hd; rw [lin_add] at he; exact he
  · exact accumulate_ok hu
  exact accumulate_ok hv

end Enclosure.Cert
end DelayedHopf
