module

public import HopfSolutions.Proof.TrackClass

/-! Damped systems driven along the three families of characteristics. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Tracks

open Passage Cells

variable {a : Data} {x y s r k c L M C D : ℝ} {v q z : ℂ} {f g : ℂ → ℂ}
variable {i : Channel} {n : ℤ} {d m : ℕ} {u w : Jet} {U V : ℂ → Jet} {S : Set ℂ}

structure Problem where
  q : Channel → ℤ → ℂ
  init : ℂ → Jet
  rhs : ℂ → Jet → Jet

def Lipschitz (a : Data) (x y : ℝ) (P : Problem) (L : ℝ) : Prop :=
  ∀ z ∈ triangle a x y, ∀ u w M, (∃ A, Bound u A) → (∃ B, Bound w B) → Bound (u-w) M → ∀ i n d,
    ‖P.rhs z u i n d - P.rhs z w i n d‖ ≤ L * freq n * M * sqTail n

structure Ready (a : Data) (x y : ℝ) (P : Problem) (c L : ℝ) : Prop where
  valid : a.Valid
  damp : 0 < c
  loss : 0 ≤ L
  re : ∀ i n, c*freq n^2 ≤ (P.q i n).re
  init : Good (wall a x y) P.init
  cont : ∀ U, Good (triangle a x y) U → ∀ i n d,
    ContinuousOn (fun z => P.rhs z (U z) i n d) (triangle a x y)
  zero : ∃ M ≥ (0:ℝ), ∀ z ∈ triangle a x y, Bound (P.rhs z 0) M
  lip : Lipschitz a x y P L

namespace Problem

def step (P : Problem) (a : Data) (x : ℝ) (U : ℂ → Jet) : ℂ → Jet :=
  fun z i n d => out x (velocity a i n) (P.q i n)
    (fun w => P.init w i n d) (fun w => P.rhs w (U w) i n d) z

def Solves (P : Problem) (a : Data) (x y : ℝ) (U : ℂ → Jet) : Prop :=
  Good (triangle a x y) U ∧ EqOn U (P.step a x U) (triangle a x y)

end Problem

variable {P : Problem}

lemma Ready.pos (h : Ready a x y P c L) (i n) : 0 < (P.q i n).re :=
  (mul_pos h.damp (sq_pos_of_pos (freq_pos n))).trans_le (h.re i n)

lemma Ready.cont_step (h : Ready a x y P c L) (hu : Good (triangle a x y) U) (i n d) :
    ContinuousOn (fun z => P.step a x U z i n d) (triangle a x y) :=
  out_cont h.valid (velocity_slope h.valid _ _) _ (h.init.cont i n d) (h.cont U hu i n d)

lemma Ready.start (h : Ready a x y P c L) : Good (triangle a x y) (P.step a x 0) := by
  obtain ⟨A,hA,ha⟩ := h.init.bounded
  obtain ⟨B,hB,hb⟩ := h.zero
  have hc := h.damp
  refine ⟨h.cont_step (good_zero _),A+B/c,by positivity,fun z hz i n d => ?_⟩
  have hv := velocity_slope h.valid i n
  have hn := sqTail_pos n
  rw [Problem.step,out,add_mul]
  apply (norm_add_le ..).trans
  apply add_le_add
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (kernel_bound (h.pos i n).le hz.1)).trans
      (ha _ (foot hv hz) i n d)
  apply drive_fixed hv hz (by positivity)
  intro r hr
  refine (hb _ (hv.back hz hr) i n d).trans ?_
  have hq : c ≤ (P.q i n).re :=
    (le_mul_of_one_le_right hc.le (one_le_pow₀ (freq_one n))).trans (h.re i n)
  exact le_trans (by field_simp; exact le_rfl : B * sqTail n ≤ B/c * sqTail n * c)
    (mul_le_mul_of_nonneg_left hq (by positivity))

lemma Ready.half (h : Ready a x y P c L) (hu : Good (triangle a x y) U)
    (hw : Good (triangle a x y) V) (hM : 0 ≤ M) (hd : Near a x y (rate c L) M U V) :
    Near a x y (rate c L) (M/2) (P.step a x U) (P.step a x V) := by
  intro z hz i n d
  have hv := velocity_slope h.valid i n
  have hn := sqTail_pos n
  simp only [Pi.sub_apply,Problem.step,out,add_sub_add_left_eq_sub]
  rw [drive_sub hv hz (h.cont _ hu i n d) (h.cont _ hw i n d),mul_right_comm (M/2)]
  apply drive_bound hv hz (by positivity)
  intro r hr
  have ha := hv.back hz hr
  obtain ⟨A,_,hA⟩ := hu.bounded
  obtain ⟨B,_,hB⟩ := hw.bounded
  have he := h.lip _ ha _ _ _ ⟨A,hA _ ha⟩ ⟨B,hB _ ha⟩ (hd _ ha) i n d
  rw [hv.re] at he
  apply he.trans
  have hh := budget h.damp L n (h.re i n)
  linarith only [mul_le_mul_of_nonneg_right hh
    (show 0 ≤ M/2*sqTail n*pace x (rate c L) r by have := pace_pos x (rate c L) r; positivity)]

lemma Ready.next (h : Ready a x y P c L) (hu : Good (triangle a x y) U) :
    Good (triangle a x y) (P.step a x U) := by
  obtain ⟨M,hM,hm⟩ := hu.near (good_zero _) (rate_nn h.damp L)
  exact (h.half hu (good_zero _) hM hm).good (rate_nn h.damp L) (by positivity) (h.cont_step hu) h.start

end Tracks
end DelayedHopf
