module

public import HopfSolutions.Proof.MixedCover

/-! The source and moving packet form one small algebra before the logarithmic cut. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Cells


variable {t w : ℤ → ℝ} {K x y d s : ℝ} {f g : ℤ → ℂ}

def blendWeight (t w : ℤ → ℝ) (d s : ℝ) (j : ℤ) := d*t j+s*w j
def mixCost (K : ℝ) := (2*K+1)*K

lemma mixCost_pos (hK : 0 < K) : 0 < mixCost K := by unfold mixCost; positivity

lemma blend_bound :
    (∀ j, ‖f j‖ ≤ x*blendWeight t w d s j) ↔ Blend t w f (x*d) (x*s) := by
  simp only [Blend,blendWeight,mul_add,← mul_assoc]

lemma Mixed.scaled (h : Mixed t w K) (hd : 0 ≤ d) (hs : 0 ≤ s) (hs' : s ≤ d)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hf : ∀ j, ‖f j‖ ≤ x*blendWeight t w d s j)
    (hg : ∀ j, ‖g j‖ ≤ y*blendWeight t w d s j) (j : ℤ) :
    ‖DelayedHopf.conv f g j‖ ≤ (mixCost K*x*y*d)*blendWeight t w d s j := by
  have hk := h.pos
  have h₁ := h.conv (mul_nonneg hx hd) (mul_nonneg hx hs)
    (mul_nonneg hy hd) (mul_nonneg hy hs) (blend_bound.mp hf) (blend_bound.mp hg)
  apply blend_bound.mpr (h.increase h₁ _ _) j
  · unfold mixCost
    linarith only [show 0 ≤ K^2*x*y*d^2 by positivity]
  · unfold mixCost
    linarith only [mul_le_mul_of_nonneg_right hs' (show 0 ≤ K*x*y*s by positivity)]

def react (u : Trace) (z : ℂ) :=
  conv (conv (u z) (fun j => conj (u (conj z) (-j)))) (u z)

def forcing (β : ℂ) (u : Trace) (j : ℤ) (z : ℂ) := β*react u z j

lemma Mixed.reaction (h : Mixed t w K) (hd : 0 ≤ d) (hs : 0 ≤ s) (hs' : s ≤ d)
    (hx : 0 ≤ x) {u : Trace} {z β : ℂ} (hβ : ‖β‖ ≤ 2)
    (hf : ∀ j, ‖u z j‖ ≤ x*blendWeight t w d s j)
    (hg : ∀ j, ‖u (conj z) j‖ ≤ x*blendWeight t w d s j) (j : ℤ) :
    ‖forcing β u j z‖ ≤ 2*mixCost K^2*x^3*d^2*blendWeight t w d s j := by
  have hm := mixCost_pos h.pos
  have ht := h.scaled hd hs hs' hx hx hf (blend_bound.mpr (h.star (blend_bound.mp hg)))
  have hi := h.scaled hd hs hs' (by positivity) hx ht hf j
  rw [forcing,norm_mul]
  exact (mul_le_mul hβ hi (norm_nonneg _) zero_le_two).trans_eq (by ring)

open Contour
variable {a : Data} {b η r : ℝ} {z : ℂ}

def envelope (a : Data) (η b r : ℝ) (z : ℂ) :=
  blendWeight (Contour.base a) (E a η r) (η^2) (F a η b z)

lemma envelope_eq (a : Data) (η b r : ℝ) (z : ℂ) (j : ℤ) :
    envelope a η b r z j = P a η j + F a η b z * E a η r j := rfl

lemma envelope_pos (he : 0 < η) (a : Data) (b r : ℝ) (z : ℂ) (j : ℤ) :
    0 < envelope a η b r z j :=
  add_pos (P_pos he ..) (mul_pos (F_pos he ..) (E_pos ..))

lemma envelope_conj (a : Data) (η b r : ℝ) (z : ℂ) :
    envelope a η b r (conj z) = envelope a η b r z := by
  simp [envelope,F,scale,exponent,φ,deltaNu,nu,Contour.r]

lemma packet_le (ha : a.Valid) (he : 0 < η) (hn : 0 < N a η)
    (hr : r ∈ Icc 0 (a.σ/2)) (b : ℝ) (z : ℂ) (j : ℤ) :
    packet a η b z j ≤ mix a * envelope a η b r z j := by
  rw [packet,envelope_eq,mul_add,mul_left_comm (mix a) (F ..)]
  apply add_le_add (le_mul_of_one_le_left (P_pos he ..).le (mix_one a))
  exact mul_le_mul_of_nonneg_left ((peak_in_E ha hn hr j).trans
    (mul_le_mul_of_nonneg_right (embed_mix a) (E_pos ..).le)) (F_pos he ..).le

end Cells
end DelayedHopf
