module

public import HopfSolutions.Proof.ArcTests

/-! The invariant bounds on the two odd, symmetric spectra after removing the logarithm. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


abbrev State := Side → ℂ → Modes

def seed (w : ℂ) : State := fun i z => start w z i
def residual (w : ℂ) (u : State) (i : Side) (z : ℂ) := u i z - start w z i
def delta (u : State) (i : Side) (z : ℂ) := u i z - e

structure Ball (w : ℂ) (u : State) : Prop where
  shape : ∀ i, ∀ z ∈ disk, Shape 1 (u i z)
  low : ∀ i r, Small r →
    Rate r (fun z => P (residual w u i z)) (0.0292*r^2) (0.0584*r)
  high : ∀ i r, Small r →
    Rate r (fun z => Arc.high (residual w u i z)) (0.025*r^2) (0.05*r)

variable {w : ℂ} {r t : ℝ} {u : State}

lemma seed_ball (w : ℂ) : Ball w (seed w) := by
  refine ⟨fun i z _ => start_shape w z i,fun i r hr => ?_,fun i r hr => ?_⟩ <;>
    have := hr.1 <;> constructor <;> intros <;>
    simp only [residual,seed,sub_self,map_zero,norm_zero] <;> positivity

lemma Ball.rest (h : Ball w u) (i : Side) (hr : Small r) :
    Rate r (residual w u i) (0.0542*r^2) (0.1084*r) := by
  apply ((h.low i r hr).whole (h.high i r hr) fun z hz =>
    (h.shape i z (hr.in_disk hz)).sub (start_shape w z i)).mono <;> exact le_of_eq (by ring)

lemma slope_norm (hw : w ∈ zone) (i : Side) : ‖slope w i‖ ≤ 0.09726 := by
  exact (slope_shape w i).parity.bound.trans
    ((add_le_add (slope_P_bound hw i) (slope_high_bound hw i)).trans_eq (by norm_num))

lemma Ball.delta_rate (h : Ball w u) (hw : w ∈ zone) (i : Side) (hr : Small r) :
    Rate r (delta u i) (0.152*r) 0.206 := by
  have h₀ := (Rate.constant (slope w i) r).mono (slope_norm hw i) le_rfl
  apply (((h.rest i hr).add ((Rate.id r).smul h₀ hr.1)).congr
    (g := delta u i) (fun z _ => by unfold delta residual start; abel)).mono
  · nlinarith only [hr.1,mul_le_mul_of_nonneg_right hr.2.le hr.1]
  linarith only [hr.2]

lemma Ball.pre_delta (h : Ball w u) (hw : w ∈ zone) (i : Side)
    (hr : Small r) (ht : t ∈ Icc (0:ℝ) 1) :
    Rate r (fun z => delta u i (t*z)) (0.152*t*r) (0.206*t) :=
  ((h.delta_rate hw i (hr.sub ht)).pre ht.1).mono (by rw [mul_assoc]) le_rfl

def linConst (L : Test) := L.a*0.0292 + L.b*0.025

def linearPart (w : ℂ) (u : State) (i : Side) (t : ℝ) (z : ℂ) :=
  linear (residual w u i (t*z))

lemma Ball.pre_linear (h : Ball w u) (L : Test) (i : Side)
    (hr : Small r) (ht : t ∈ Icc (0:ℝ) 1) :
    Rate r (fun z => L.T (linearPart w u i t z)) (linConst L*t^2*r^2)
      (2*linConst L*t^2*r) := by
  have hs := hr.sub ht
  have hh := (h.low i _ hs).lin (h.high i _ hs) L (fun z hz =>
    (h.shape i z (hs.in_disk hz)).sub (start_shape w z i))
  apply (hh.pre ht.1).mono <;> unfold linConst <;> exact le_of_eq (by ring)

end Arc
end DelayedHopf
