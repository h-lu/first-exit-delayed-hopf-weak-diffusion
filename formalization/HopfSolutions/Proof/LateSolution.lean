module

public import HopfSolutions.Proof.HorizontalStep

/-! An analytic fixed point up to the chosen face, and identification with every real mild solution. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Late


open Contour Cells DiskFlow
variable {a : Data} {η B e χ h : ℝ} {p : Params} {U : Pair}
  {u : Trace} {t : ℂ} {j : ℤ} {i : Side}


structure Solution (a : Data) (η B e χ h : ℝ) (p : Params) (U : Pair) (u : Trace) : Prop
    extends Frame a η B e χ h p U, Invariant a η B e p U u where
  fixed : Iteration.Fixed (slab a η B e) a η (-beta χ) u

theorem Frame.solve (q : Frame a η B e χ h p U) :
    ∃ v, Solution a η B e χ h p U v := by
  let f := Iteration.approx a η (-beta χ) (Late.seed a η U)
  have hf (n : ℕ) : Invariant a η B e p U (f n) := by
    induction n with
    | zero => exact q.initial
    | succ n ih =>
      rw [show f (n+1) = Iteration.picard a η (-beta χ) (f n) from Iteration.succ ..]
      exact q.invariant ih
  obtain ⟨v,hv,ht,hc⟩ := Iteration.bounded_limit q.ha q.domain (u := Late.seed a η U)
    (fun n => ⟨(hf n).reg,q.bounded (hf n)⟩)
  refine ⟨v,q,⟨hv.1,?_,?_⟩,ht⟩
  · intro z hz j
    exact le_of_tendsto (hc z (q.early_subset hz) j).norm
      (Eventually.of_forall fun n => (hf n).early z hz j)
  intro t hs j
  have h₁ : Tendsto (fun n => difference a η U (f n) t j)
      atTop (𝓝 (difference a η U v t j)) :=
    ((hc _ (q.in_region hs) j).div_const _).sub_const _
  exact le_of_tendsto h₁.norm (Eventually.of_forall fun n => (hf n).late t hs j)

namespace Solution
variable (q : Solution a η B e χ h p U u)
include q

lemma axis (ht : slow a η e ∈ a.window) {v : Trajectory}
    (hv : Mild a η (-beta χ) v) {x : ℝ} (hx : x ∈ Icc (-a.T) (slow a η e)) :
    fourierCoeff (v x) = u x ∧
    ‖v x‖ ≤ p.uniform a B*alg*Real.sqrt η := by
  have h := q.toFrame
  have he := (slow_iff a h.he).mpr h.cap
  have hb := h.bounded q.toInvariant
  have hu := q.fixed.match_real h.ha h.he h.roof.toApex he ht h.fixed_weight h.upper
    ⟨q.reg,hb⟩ hv hx
  exact ⟨hu,(hb.real_norm h.ha h.roof.toApex he h.fixed_weight h.upper hx hu).trans_eq
    (by unfold alg; ring)⟩

lemma correction (ht : t ∈ region a η B e) (j : ℤ) :
    difference a η U u t j = scaled a η (Iteration.response a η (-beta χ) u) t j -
      patch a η U t j := by
  rw [← step_error q.he]
  simp only [difference,scaled,q.fixed (q.toFrame.in_region ht)]

lemma rest (ht : t ∈ region a η B e) (hj : |index a η j| ≠ 1) :
    scaled a η u t j = scaled a η (Initial.exactMode a η) t j +
      scaled a η (Iteration.response a η (-beta χ) u) t j := by
  have h := q.correction ht j
  rw [difference,patch_add q.he,patch_rest hj,add_zero,sub_zero] at h
  exact (sub_eq_iff_eq_add'.mp h)

end Solution

end Late
end DelayedHopf
