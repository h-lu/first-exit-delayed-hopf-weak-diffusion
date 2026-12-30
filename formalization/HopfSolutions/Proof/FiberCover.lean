module

public import HopfSolutions.Proof.Convolution
public import HopfSolutions.Proof.CellMass

/-! Reusable coefficient estimates for Mathlib's discrete additive convolution. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Cells


open Wiener
variable {n : ℤ} {w t : ℤ → ℝ} {M : ℝ}

def left (p : Fiber n) := p.val.1
def right (p : Fiber n) := p.val.2

lemma left_inj : Function.Injective (left (n := n)) := by
  intro i j e
  apply Subtype.ext
  apply Prod.ext e
  change i.val.1 = j.val.1 at e
  linarith only [fiber_sum i,fiber_sum j,e]

lemma right_inj : Function.Injective (right (n := n)) := by
  intro i j e
  apply Subtype.ext
  apply Prod.ext _ e
  change i.val.2 = j.val.2 at e
  linarith only [fiber_sum i,fiber_sum j,e]

lemma fiber_mass (ht : Summable t) (hp : ∀ i, 0 ≤ t i) (n : ℤ) :
    (∑' p : Fiber n, (t (left p) + t (right p))) ≤ 2 * (∑' i, t i) := by
  have hl := ht.comp_injective (left_inj (n := n))
  have hr := ht.comp_injective (right_inj (n := n))
  change (∑' p : Fiber n, ((t ∘ left) p + (t ∘ right) p)) ≤ _
  rw [hl.tsum_add hr,two_mul]
  exact add_le_add
    (Summable.tsum_le_tsum_of_inj left left_inj (fun i _ => hp i) (fun _ => le_rfl) hl ht)
    (Summable.tsum_le_tsum_of_inj right right_inj (fun i _ => hp i) (fun _ => le_rfl) hr ht)

structure Cover (w : ℤ → ℝ) (M : ℝ) : Prop where
  pos : ∀ i, 0 < w i
  even : ∀ i, w (-i) = w i
  sum : Summable w
  mass : (∑' i, w i) ≤ M
  prod : ∀ n, major w w n ≤ M*w n

lemma from_product (ht : Summable t) (hp : ∀ i, 0 ≤ t i)
    (hm : 32*(∑' i, t i) ≤ M)
    (hw : ∀ i, 0 < w i) (he : ∀ i, w (-i) = w i)
    (hb : ∀ i, w i ≤ t i)
    (hh : ∀ i j, w i*w j ≤ 16*w (i+j)*(t i+t j)) : Cover w M := by
  have hs : Summable w := ht.of_nonneg_of_le (fun i => (hw i).le) hb
  refine ⟨hw,he,hs,(hs.tsum_le_tsum hb ht).trans (by linarith [show 0 ≤ ∑' i, t i from tsum_nonneg hp]),?_⟩
  intro n
  have hw' : 0 ≤ w := fun i => (hw i).le
  have hc : Summable (fun p : Fiber n => w p.val.1*w p.val.2) :=
    (hs.mul_of_nonneg hs hw' hw').subtype _
  have hr := ((ht.comp_injective (left_inj (n := n))).add
    (ht.comp_injective (right_inj (n := n)))).mul_left (16*w n)
  let T (p : Fiber n) := t (left p)+t (right p)
  have hv : major w w n ≤ ∑' p : Fiber n, 16*w n*T p := by
    refine hc.tsum_le_tsum ?_ hr
    intro p
    simpa only [T,left,right,fiber_sum p] using hh p.val.1 p.val.2
  have h0 := hw n
  rw [tsum_mul_left] at hv
  apply hv.trans
  exact (mul_le_mul_of_nonneg_left (fiber_mass ht hp n) (by positivity : 0 ≤ 16*w n)).trans
    (by linarith only [mul_le_mul_of_nonneg_right hm h0.le])

lemma Cover.mono (h : Cover w M) {K : ℝ} (hk : M ≤ K) : Cover w K :=
  ⟨h.pos,h.even,h.sum,h.mass.trans hk,fun n =>
    (h.prod n).trans (mul_le_mul_of_nonneg_right hk (h.pos n).le)⟩

lemma Cover.fiber (h : Cover w M) (n : ℤ) :
    HasSum (fun p : Fiber n => w p.val.1*w p.val.2) (major w w n) := by
  have hp : 0 ≤ w := fun i => (h.pos i).le
  exact ((h.sum.mul_of_nonneg h.sum hp hp).subtype _).hasSum

lemma Cover.conv (h : Cover w M) {f g : ℤ → ℂ} {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hf : ∀ i, ‖f i‖ ≤ x*w i) (hg : ∀ i, ‖g i‖ ≤ y*w i)
    (n : ℤ) : ‖DelayedHopf.conv f g n‖ ≤ x*y*M*w n := by
  rw [conv_fiber, mul_assoc (x*y)]
  have ht := (h.fiber n).mul_left (x*y)
  have hp (p : Fiber n) : ‖f p.val.1*g p.val.2‖ ≤ x*y*(w p.val.1*w p.val.2) := by
    rw [norm_mul,mul_mul_mul_comm x y]
    exact mul_le_mul (hf _) (hg _) (norm_nonneg _) (mul_nonneg hx (h.pos _).le)
  have hs := ht.summable.of_norm_bounded hp
  exact (hs.hasSum.norm_le_of_bounded ht hp).trans
    (mul_le_mul_of_nonneg_left (h.prod n) (mul_nonneg hx hy))

end Cells
end DelayedHopf
