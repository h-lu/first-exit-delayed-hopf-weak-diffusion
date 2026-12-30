module

public import HopfSolutions.Proof.ExactForms

/-! A center can be rounded arbitrarily if its full residual fits the remaining radius. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Enclosure.Cert

open EvenFlow


open GI

def low (m : GI) (l b : ℤ) (d : Box) (mag : ℤ) (c : GI) (rad extra E : ℤ) :=
  check (GI.times 4000 (sub (GI.times 6 (prod m d.c)) (GI.times S c)))
    (4000*(6*(l*d.r)-S*rad-S*extra-6*(b*mag))-6*E)

lemma low_ok {m c : GI} {l b mag rad extra E : ℤ} {d : Box}
    (h : low m l b d mag c rad extra E = true) :
    ‖6*(m.val*d.read.c)-c.val‖+lin rad+(6*(quad E/4000)+lin extra)+6*lin b*lin mag ≤
      6*lin l*d.read.r := by
  have he := check_quad h
  rw [val2_scale,val2_sub,val2_scale,val2_prod,val2_S,norm_mul,
    quad_sub,quad_scale,quad_sub,quad_sub,quad_sub,quad_scale,quad_mul,quad_S,quad_S,
    quad_scale,quad_mul,quad_scale] at he
  push_cast at he
  rw [Complex.norm_ofNat] at he
  dsimp only [Box.read]
  linarith only [he]

def checkX (i : ℕ) (k : Knot) (d : Stage) :=
  low (GI.real (3*S+mid i)) (3*S+tick (i+1)) (delta i) d.x d.mx
    (cx k.q) (rx (rad k.q)) (2*k.b.u+k.b.v) (x4 i k.b)

def checkZ (p : Box) (i : ℕ) (k : Knot) (d : Stage) :=
  low (sub (GI.real (mid i)) p.c) S (delta i+p.r) d.z d.mz
    (cz k.q) (rz (rad k.q)) 0 (z4 i k.b)

def checkT (p : Box) (i : ℕ) (k : Knot) (d : Stage) :=
  low (add (GI.real (mid i)) (GI.times 3 p.c)) (3*S-tick i) (delta i+3*p.r) d.t d.mt
    (ct k.q) (rt (rad k.q)) (2*k.b.v+k.b.u) (t4 i k.b)

variable {i : ℕ} {k : Knot} {d : Stage} {p : Box}

lemma checkX_ok (h : checkX i k d = true) :
    ‖6*((3+((cell i).mid:ℂ))*d.read.x.c)-rx (centers k.read.q)‖ + rx (radii k.read.q) +
        (6*ex (cell i).h k.read.b+2*k.read.b.u+k.read.b.v) + 6*(cell i).gap*d.read.mx ≤
        6*(3+(cell i).l)*d.read.x.r := by
  have he := low_ok h
  rw [val_real,cx_eq,rx_eq,x4_eq] at he
  simp only [lin_add,lin_mul,lin_S,tick_left,mid_eq,delta_eq] at he
  push_cast at he
  rw [mul_one] at he
  dsimp only [Knot.read,budget,Stage.read,Box.read] at he ⊢
  linarith only [he]

lemma checkZ_ok (h : checkZ p i k d = true) :
    ‖6*((((cell i).mid:ℂ)-p.read.c)*d.read.z.c)-rz (centers k.read.q)‖ + rz (radii k.read.q) +
      6*ez (cell i).h k.read.b + 6*((cell i).gap+p.read.r)*d.read.mz ≤ 6*1*d.read.z.r := by
  have he := low_ok h
  rw [val_sub,val_real,cz_eq,rz_eq,z4_eq] at he
  simp only [lin_add,lin_S,lin_zero,mid_eq,delta_eq] at he
  dsimp only [Knot.read,Stage.read,Box.read] at he ⊢
  linarith only [he]

lemma checkT_ok (h : checkT p i k d = true) :
    ‖6*((((cell i).mid:ℂ)+3*p.read.c)*d.read.t.c)-rt (centers k.read.q)‖ + rt (radii k.read.q) +
      (6*et (cell i).h k.read.b+2*k.read.b.v+k.read.b.u) + 6*((cell i).gap+3*p.read.r)*d.read.mt ≤
      6*(3-(cell i).h)*d.read.t.r := by
  have he := low_ok h
  rw [val_add,val_real,val_times,ct_eq,rt_eq,t4_eq] at he
  simp only [lin_add,lin_mul,lin_sub,lin_S,tick_right,mid_eq,delta_eq] at he
  push_cast at he
  rw [mul_one] at he
  dsimp only [Knot.read,budget,Stage.read,Box.read] at he ⊢
  linarith only [he]

end Enclosure.Cert
end DelayedHopf
