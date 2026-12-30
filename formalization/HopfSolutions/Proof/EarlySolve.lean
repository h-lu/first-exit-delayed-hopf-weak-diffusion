module

public import HopfSolutions.Proof.PicardLimit
public import HopfSolutions.Proof.CutRegion

/-! The actual nonlinear solution on the entire early sector with its uniform order-η correction. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Iteration


open Contour Cells
variable {a : Data} {b e η r C : ℝ} {β : ℂ} {u : Trace}

lemma Early.initial (ha : a.Valid) (h : Early a η b e C) (hr : r ∈ Icc 0 (a.σ/2)) :
    Ball a η b e r (size a C) (Initial.exactMode a η) := by
  intro z hz j
  exact (h.linear ha hr z hz j).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (envelope_pos h.small.1 ..).le)

lemma Early.invariant (ha : a.Valid) (h : Early a η b e C) (hr : r ∈ Icc 0 (a.σ/2))
    (hs : error a C*η ≤ 1) (hβ : ‖β‖ ≤ 2)
    (hu : Ball a η b e r (size a C) u) (hf : Regular (wedge a b e) u) (n : ℕ) :
    Regular (wedge a b e) (approx a η β u n) ∧
      Ball a η b e r (size a C) (approx a η β u n) := by
  have hm := size_pos a h.pos
  have hk := mix_pos a
  induction n with
  | zero => exact ⟨hf,hu⟩
  | succ n ih =>
    rw [succ]
    exact ⟨ih.1.picard ha h.apex h.start (E_cover h.site hr.1)
        (ih.2.coarse ha h hr hm.le) (by positivity) η β,
      h.enclose ha hr ih.2 ih.1 hβ hs⟩

structure EarlySolution (a : Data) (η b e r C : ℝ) (β : ℂ) (u : Trace) : Prop where
  reg : Regular (wedge a b e) u
  fixed : Fixed (wedge a b e) a η β u
  ball : Ball a η b e r (size a C) u
  correction : Ball a η b e r (error a C*η) (fun z j => u z j - Initial.exactMode a η z j)

lemma Early.solve (ha : a.Valid) (h : Early a η b e C) (hr : r ∈ Icc 0 (a.σ/2))
    (hs : error a C*η ≤ 1) (hβ : ‖β‖ ≤ 2) :
    ∃ u, EarlySolution a η b e r C β u := by
  have hm := size_pos a h.pos
  have hk := mix_pos a
  let M := size a C*(mix a+1)*η^2
  have hd : Domain a η b e β (E a η r) alg M :=
    ⟨h.small.1,h.apex,h.start,hβ,E_cover h.site hr.1,alg_pos.le,by unfold M; positivity⟩
  have hi := h.invariant ha hr hs hβ (h.initial ha hr)
    (fun j => Approximable.of_entire (Initial.entire a η j))
  obtain ⟨v,hv,ht,hc⟩ := bounded_limit ha hd (u := Initial.exactMode a η)
    (fun n => ⟨(hi n).1,(hi n).2.coarse ha h hr hm.le⟩)
  have hu : Ball a η b e r (size a C) v := fun z hz j =>
    le_of_tendsto (hc z hz j).norm (Eventually.of_forall fun n => (hi n).2 z hz j)
  refine ⟨v,hv.1,ht,hu,fun z hz j => ?_⟩
  change ‖v z j - _‖ ≤ _
  rw [← ht hz,picard,add_sub_cancel_left]
  exact hu.correct ha h hr hm.le hv.1 hβ z hz j

theorem earlySolution (ha : a.Valid) {B : ℝ} (hB : 0 < B) :
    ∃ C > (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), Early a η (slow a η B) (gate a η) C ∧
      ∀ β : ℂ, ‖β‖ ≤ 2 → ∀ r ∈ Icc 0 (a.σ/2),
        ∃ u, EarlySolution a η (slow a η B) (gate a η) r C β u := by
  obtain ⟨K,hK,h⟩ := early ha hB
  exact ⟨K,hK,h.mono fun _ hh =>
    ⟨hh.1,fun _ hβ _ hr => hh.1.solve ha hr hh.2 hβ⟩⟩

end Iteration
end DelayedHopf
