module

public import HopfSolutions.Proof.DependScheme

/-! An invariant neighborhood for the plain iterates starting at an existing solution. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Dependence

open Tracks Cells Passage Metric
variable {a : Data} {b : Setup} {x y s t r k c L M C D A B K R T η χ : ℝ}
variable {z w ξ : ℂ} {i : Channel} {n : ℤ} {d m : ℕ} {u v : Jet} {S : Set ℂ}
variable {U V G : ℂ → Jet} {f g : ℂ → ℤ → ℂ}

variable {P : Map} {W : ℂ → Path} {Y : Set ℂ} {ε : ℝ}

def iter (P : Map) (U : Path) (j : ℕ) (w : ℂ) := (P w)^[j] U

lemma iter_succ (P : Map) (U : Path) (j : ℕ) (w : ℂ) :
    iter P U (j+1) w = P w (iter P U j w) := Function.iterate_succ_apply' ..

structure Disk (a : Data) (x y k M : ℝ) (S : Set ℂ) (P : Map) (W : ℂ → Path)
    (z : ℂ) (Y : Set ℂ) (ε : ℝ) : Prop extends Scheme a x y k M S P W where
  sub : Y ⊆ S
  mem : z ∈ Y
  isOpen : IsOpen Y
  ep : 0 < ε
  slack : ε*pace x k y ≤ 1
  initial : ∀ w ∈ Y, Near a x y k (ε/2) (P w (W z)) (W z)

namespace Disk
variable (h : Disk a x y k M S P W z Y ε)
include h

lemma stable (hw : w ∈ Y) (j : ℕ) : Inside a x y (M+1) (iter P (W z) j w) ∧
    Near a x y k ε (iter P (W z) j w) (W z) := by
  have hz := h.sub h.mem
  have he := h.ep
  induction j with
  | zero =>
    refine ⟨h.reserve hz,fun t _ => ?_⟩
    simp only [iter,Function.iterate_zero_apply,sub_self]
    exact zero_bound.mono (mul_pos he (pace_pos ..)).le
  | succ j ih =>
    rw [iter_succ]
    have hh := ((h.half w (h.sub hw) _ _ ih.1 (h.reserve hz) ε he.le ih.2).add
      (h.initial w hw)).mono (by linarith : ε/2+ε/2 ≤ ε)
    refine ⟨⟨hh.good h.nn he.le (h.cont w (h.sub hw) _ ih.1) (h.good z hz),fun t ht => ?_⟩,hh⟩
    have hu := (hh t ht).mono ((mul_le_mul_of_nonneg_left (pace_le h.nn ht.2.1) he.le).trans h.slack)
    simpa only [sub_add_cancel,add_comm 1 M] using hu.add ((h.small hz).2 t ht)

lemma analytic (j : ℕ) (t : ℂ) (ht : t ∈ triangle a x y) :
    Hol Y (fun w => iter P (W z) j w t) := by
  induction j generalizing t with
  | zero => exact fun _ _ _ => differentiableOn_const _
  | succ j ih =>
    simp_rw [iter_succ]
    exact h.hol Y h.sub h.isOpen (iter P (W z) j) (fun _ hw => (h.stable hw j).1) ih t ht
end Disk

end Dependence
end DelayedHopf
