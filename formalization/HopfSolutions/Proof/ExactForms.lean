module

public import HopfSolutions.Proof.ExactErrors

/-! Integer linear forms for the low modes and their radii. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Enclosure.Cert

open EvenFlow


open GI

def rad (q : Quad Box) : Quad ℤ := ⟨q.f.r,q.x.r,q.z.r,q.t.r⟩
def cx (q : Quad Box) :=
  add (add (add (GI.times 4 q.f.c) (GI.times 4 q.x.c)) (GI.times 2 q.z.c)) (GI.times 2 q.t.c)
def cz (q : Quad Box) :=
  add (add (add (GI.times 2 q.f.c) q.x.c) (GI.times 4 q.z.c)) (GI.times 2 q.t.c)
def ct (q : Quad Box) :=
  add (add (add (GI.times 2 q.f.c) (GI.times 2 q.x.c)) (GI.times 4 q.z.c)) (GI.times 4 q.t.c)
def cg (d : Stage) :=
  add (add (GI.times 2 d.x.c) (GI.times 2 d.z.c)) d.t.c

lemma rx_eq (k : Knot) : lin (rx (rad k.q)) = rx (radii k.read.q) := by
  simp only [rx,lin_add,lin_mul]
  push_cast; rfl
lemma rz_eq (k : Knot) : lin (rz (rad k.q)) = rz (radii k.read.q) := by
  simp only [rz,lin_add,lin_mul]
  push_cast; rfl
lemma rt_eq (k : Knot) : lin (rt (rad k.q)) = rt (radii k.read.q) := by
  simp only [rt,lin_add,lin_mul]
  push_cast; rfl
lemma rg_eq (d : Stage) : lin (rg d.x.r d.z.r d.t.r) = rg d.read.x.r d.read.z.r d.read.t.r := by
  simp only [rg,lin_add,lin_mul]
  push_cast; rfl

lemma cx_eq (k : Knot) : (cx k.q).val = rx (centers k.read.q) := by
  simp only [cx,val_add,val_times]
  push_cast; rfl
lemma cz_eq (k : Knot) : (cz k.q).val = rz (centers k.read.q) := by
  simp only [cz,val_add,val_times]
  push_cast; rfl
lemma ct_eq (k : Knot) : (ct k.q).val = rt (centers k.read.q) := by
  simp only [ct,val_add,val_times]
  push_cast; rfl
lemma cg_eq (d : Stage) : (cg d).val = rg d.read.x.c d.read.z.c d.read.t.c := by
  simp only [cg,val_add,val_times]
  push_cast; rfl

def checkG (i : ℕ) (k : Knot) (d : Stage) :=
  check (GI.times 4000 (sub (GI.times 6 d.g.c) (cg d)))
    (4000*(6*d.g.r-rg d.x.r d.z.r d.t.r)-6*g4 i k.b)

lemma checkG_ok {i : ℕ} {k : Knot} {d : Stage} (h : checkG i k d = true) :
    ‖6*d.read.g.c-rg d.read.x.c d.read.z.c d.read.t.c‖ +
      rg d.read.x.r d.read.z.r d.read.t.r + 6*eg (cell i).h k.read.b ≤ 6*d.read.g.r := by
  have he := check_lin h
  rw [val_times,val_sub,val_times,cg_eq,norm_mul,lin_sub,lin_mul,lin_sub,lin_mul,rg_eq,
    lin_mul,g4_eq] at he
  push_cast at he
  rw [Complex.norm_ofNat] at he
  change ‖6*d.g.c.val-rg d.read.x.c d.read.z.c d.read.t.c‖ +
    rg d.read.x.r d.read.z.r d.read.t.r + 6*eg (cell i).h (budget k.b) ≤ 6*lin d.g.r
  linarith only [he]

end Enclosure.Cert
end DelayedHopf
