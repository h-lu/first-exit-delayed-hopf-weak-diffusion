module

public import HopfSolutions.Proof.ArcBall
import Mathlib.Tactic.Module

/-! Exact splitting of the cubic at the fundamental pair. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


def cubic (a b c : Modes) := (1/3:ℂ) • mul (mul a b) c

def quadratic (a b c : Modes) :=
  mul (mul a b) e + mul (mul a c) e + mul (mul b c) e + mul (mul a b) c

def nonlinear (u : State) (i : Side) (z : ℂ) (p : Plane) :=
  quadratic (delta u i (p.1*z)) (delta u i (p.2*z)) (delta u i.other (part p*z))

def rest3 (w : ℂ) (u : State) (i : Side) (z : ℂ) (p : Plane) :=
  (1/3:ℂ) • (linearPart w u i p.1 z + linearPart w u i p.2 z +
    linearPart w u i.other (part p) z + nonlinear u i z p)

def raw (u : State) (i : Side) (z : ℂ) (p : Plane) :=
  cubic (u i (p.1*z)) (u i (p.2*z)) (u i.other (part p*z))

def term (w : ℂ) (u : State) (i : Side) (z : ℂ) (p : Plane) :=
  factor (a3 w p) z • raw u i z p

def lead (w : ℂ) (i : Side) (p : Plane) :=
  a3 w p • base + localSlope w i p

def err (w : ℂ) (u : State) (i : Side) (z : ℂ) (p : Plane) :=
  factor (a3 w p) z • rest3 w u i z p +
  drift (a3 w p) z • (z • localSlope w i p) + second (a3 w p) z • base

lemma cubic_expansion (a b c : Modes) :
    cubic (e+a) (e+b) (e+c) = base +
      (1/3:ℂ) • (linear a + linear b + linear c + quadratic a b c) := by
  simp only [cubic,base,linear,quadratic,map_add,_root_.add_apply]
  rw [mul_comm' a e,mul_flip e b e,mul_flip e a e,
    mul_comm' e b,mul_flip b e c,mul_comm' e a,mul_flip a e c]
  module

lemma delta_linear (w : ℂ) (u : State) (i : Side) (z : ℂ) (t : ℝ) :
    linear (delta u i (t*z)) =
    linearPart w u i t z + ((t:ℂ)*z) • linear (slope w i) := by
  simp only [delta,linearPart,residual,start,linear,map_sub,map_add,map_smul]
  abel

lemma raw_eq (w : ℂ) (u : State) (i : Side) (z : ℂ) (p : Plane) :
    raw u i z p = base + z • localSlope w i p + rest3 w u i z p := by
  have h := cubic_expansion (delta u i (p.1*z)) (delta u i (p.2*z))
    (delta u i.other (part p*z))
  have he (j y) : e + delta u j y = u j y := add_sub_cancel ..
  simp only [he,delta_linear w] at h
  rw [raw,h,localSlope,rest3,nonlinear,ls,ls]
  module

lemma term_eq (w : ℂ) (u : State) (i : Side) (z : ℂ) (p : Plane) :
    term w u i z p = base + z • lead w i p + err w u i z p := by
  rw [term,raw_eq w,lead,err,second,drift]
  module

end Arc
end DelayedHopf
