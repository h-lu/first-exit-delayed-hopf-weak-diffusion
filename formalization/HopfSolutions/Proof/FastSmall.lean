module

public import HopfSolutions.Proof.FastSystem

/-! Quantitative smallness conditions on the fast time interval. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Fast

open Tracks Passage Spectral
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ x y s t T A M D : ℝ}
variable {z c : ℂ} {I : Set ℝ} {i : Channel} {X : Space} {m d : ℕ} {n : ℤ}
variable {J P Q : Jet} {U V W : ℝ → Jet} {p q : ℤ → ℝ}
variable {F : System}

structure Conditions (F : System) (m : ℕ) (r T K C M H : ℝ) : Prop where
  time : 0 ≤ T
  radius : 0 < r
  heat : Heat F.heat K
  cont : ∀ i n, ContinuousOn (fun t => F.shift t i n) (Icc 0 T)
  drift : 0 ≤ C
  cost : ∀ t ∈ Icc 0 T, ∀ i n,
    ‖F.shift t i n‖ + loss m r (F.first i n) (F.second i n)/r*m ≤ C*freq n
  cubic : 0 ≤ M
  factor : ∀ i, ‖F.factor i‖ ≤ M
  source : Control m r (fun _ => 1) F.feed H

def Shrinks (T K C M A : ℝ) := charge K T * (C + M*(3*A^2)) ≤ 1/2

structure Small (F : System) (m : ℕ) (r T K C M H A : ℝ) (P : Jet) : Prop
    extends Conditions F m r T K C M H where
  init : Control m r freq P (A/4)
  force : charge K T * H ≤ A/4
  half : Shrinks T K C M A

def Close (m : ℕ) (r T B : ℝ) (U V : ℝ → Jet) :=
  ∀ t ∈ Icc 0 T, Budget m r B (U t - V t)

namespace Conditions
variable (h : Conditions F m r T K C M H)
include h
lemma nn : 0 ≤ charge K T := charge_nn (zero_le_one.trans h.heat.one) h.time

lemma load (hp : Budget m r A P) (ht : t ∈ Icc 0 T) :
    Control m r (fun _ => 1) (F.load t P) (C*A+M*A^3+H) :=
  add_control h.radius.le (fun _ => le_rfl)
    (add_control h.radius.le (fun _ => le_rfl)
      (System.lin_bound h.radius h.drift hp (h.cost t ht))
      (System.react_bound h.radius.le h.cubic h.factor
        (cubic_est (hp.lines h.radius) h.radius hp.bound))) h.source

lemma difference (hp : Budget m r A P) (hq : Budget m r A Q) (hd : Budget m r B (P-Q))
    (ht : t ∈ Icc 0 T) :
    Control m r (fun _ => 1) (F.load t P - F.load t Q) ((C+M*(3*A^2))*B) := by
  rw [System.load_sub,add_mul,mul_assoc M]
  exact add_control h.radius.le (fun _ => le_rfl)
    (System.lin_bound h.radius h.drift hd (h.cost t ht))
    (System.react_bound h.radius.le h.cubic h.factor (cubic_diff h.radius hp hq hd))

lemma step_close (hu : Path (Icc 0 T) m r A U) (hv : Path (Icc 0 T) m r A V)
    (hd : Close m r T B U V) (hs : Shrinks T K C M A) (P) :
    Close m r T (B/2) (F.step m T P U) (F.step m T P V) := by
  have hu' := System.load_cont h.cont h.radius hu
  have hv' := System.load_cont h.cont h.radius hv
  intro t ht
  rw [System.step,System.step,propagated_sub hu' hv' ht,sub_self]
  have hc : Coherent (Icc 0 T) ((fun t => F.load t (U t)) - fun t => F.load t (V t)) :=
    fun i n d => (hu' i n d).sub (hv' i n d)
  refine (h.heat.propagate_bound h.radius.le ht (budget_zero m r).bound hc
    (fun s hs => h.difference (hu.budget s hs) (hv.budget s hs) (hd s hs) hs)).le ?_
  rw [zero_add,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hs (hd t ht).nn).trans_eq (by ring)

lemma fixed (hu : Path (Icc 0 T) m r A U) (he : F.Solves m T P U) :
    EqOn U (F.step m T P U) (Icc 0 T) :=
  Evolution.fixed he (System.load_cont h.cont h.radius hu) hu.budget

end Conditions


namespace Small
variable (h : Small F m r T K C M H A P)
include h

lemma nonneg : 0 ≤ A := by linarith only [(h.init .direct).nn]

lemma next (hu : Path (Icc 0 T) m r A U) : Path (Icc 0 T) m r A (F.step m T P U) := by
  have hc := System.load_cont h.cont h.radius hu
  refine ⟨propagated_cont hc m F.heat P, fun t ht => ?_⟩
  refine (h.heat.propagate_bound h.radius.le ht h.init hc
    (fun s hs => h.load (hu.budget s hs) hs)).le ?_
  have h₁ := mul_le_mul_of_nonneg_right h.half h.nonneg
  have h₂ := h.toConditions.nn
  have h₃ := h.cubic
  have h₄ := h.nonneg
  linarith only [h₁,h.force,show 0 ≤ charge K T*M*A^3 by positivity]

end Small

lemma Path.le (h : Path I m r A U) (hab : A ≤ B) : Path I m r B U :=
  ⟨h.cont,fun t ht => (h.budget t ht).le hab⟩

lemma Path.close (hr : 0 ≤ r) (hu : Path (Icc 0 T) m r A U)
    (hv : Path (Icc 0 T) m r A V) : Close m r T (A+A) U V :=
  fun t ht => (hu.budget t ht).sub hr (hv.budget t ht)

end Fast
end DelayedHopf
