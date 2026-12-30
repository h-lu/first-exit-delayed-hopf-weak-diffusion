module

public import HopfSolutions.Proof.ReturnFlight

/-! Chaining symmetric endpoint bounds with a common additive error scale. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace ReturnMap

open Passage Tracks Spectral Carrier Scaled Modal Segment
open DelayedHopf.Growth hiding amp part
open ZeroMode ZeroMode.Estimates ZeroMode.Scalar

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N D : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ}
variable {J : Jet} {P Q : Field.Packet} {f g : Field.Series}
variable {G : Trace} {U V : ℂ → Jet} {S : Set ℂ}
variable {h : Scene a b η χ χ₀ ρ κ C K L H F}

structure Link (B δ x y : ℝ) : Prop where
  bound : 0 ≤ B
  cost : 0 ≤ δ
  left : 0 ≤ x
  right : 0 ≤ y
  forward : y ≤ B*(x+δ)
  backward : x ≤ B*(y+δ)

lemma Link.symm (h : Link B δ x y) : Link B δ y x :=
  ⟨h.bound,h.cost,h.right,h.left,h.backward,h.forward⟩

def chain (B C : ℝ) := B*C+B+C

lemma Link.join (h : Link B δ x y) (k : Link C δ y r) : Link (chain B C) δ x r := by
  have hb := h.bound
  have hc := k.bound
  have he := h.cost
  have hx := h.left
  have hr := k.right
  unfold chain
  refine ⟨by positivity,he,hx,hr,k.forward.trans ?_,h.backward.trans ?_⟩
  · apply (mul_le_mul_of_nonneg_left (add_le_add_left h.forward δ) hc).trans
    linarith only [show 0 ≤ B*(x+δ) by positivity,show 0 ≤ C*x by positivity]
  · apply (mul_le_mul_of_nonneg_left (add_le_add_left k.backward δ) hb).trans
    linarith only [show 0 ≤ C*(r+δ) by positivity,show 0 ≤ B*r by positivity]

lemma Link.loosen (h : Link B δ x y) (he : δ ≤ ε) : Link B ε x y :=
  ⟨h.bound,h.cost.trans he,h.left,h.right,
    h.forward.trans (mul_le_mul_of_nonneg_left (by linarith) h.bound),
    h.backward.trans (mul_le_mul_of_nonneg_left (by linarith) h.bound)⟩

lemma Link.divide (h : Link B δ x y) (hr : 0 < r) : Link B (δ/r) (x/r) (y/r) := by
  refine ⟨h.bound,div_nonneg h.cost hr.le,div_nonneg h.left hr.le,
    div_nonneg h.right hr.le,?_,?_⟩ <;> rw [← add_div,← mul_div_assoc] <;>
    apply div_le_div_of_nonneg_right _ hr.le
  · exact h.forward
  exact h.backward

lemma related (hx : 0 ≤ x) (hy : 0 ≤ y) (he : 0 ≤ δ) (hb : 0 ≤ B)
    (h : |x-y| ≤ B*δ) : Link (B+1) δ x y := by
  obtain ⟨hh,ht⟩ := abs_le.mp h
  exact ⟨by positivity,he,hx,hy,by nlinarith,by nlinarith⟩

lemma scaled_link (hx : 0 ≤ x) (hy : 0 ≤ y) (he : 0 ≤ δ) (hb : 0 ≤ B)
    (hc : 0 ≤ C) (h : y ≤ (x+B*δ)*C) (k : x ≤ (y+B*δ)*C) :
    Link ((B+1)*C) δ x y := by
  refine ⟨by positivity,he,hx,hy,h.trans ?_,k.trans ?_⟩
  · linarith only [show 0 ≤ B*x*C by positivity,show 0 ≤ C*δ by positivity]
  · linarith only [show 0 ≤ B*y*C by positivity,show 0 ≤ C*δ by positivity]

end ReturnMap
end DelayedHopf
