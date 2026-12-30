module

public import HopfSolutions.Proof.PicardReference

/-! Simultaneous realization of all the real-axis estimates for a given analytic sheet. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Picard

open Metric Persist
variable {a : Data} {η χ s t r R x y v δ A B C D H K M P : ℝ}
variable {X : Space} {f g : ℂ → ℂ} {u : Trajectory} {z w : ℂ} {n m : ℕ}

variable {d : Frame} {l : Filter Frame} {F G U W V : Family}
variable {k b : ℝ} {κ : Frame → ℝ} {φ ψ : ℝ → ℂ}
variable {Y Z : ℝ → ℝ → ℂ}

lemma reference (h : Smooth a F d) (hv : Accuracy a F d B)
    (ha : Sheet a d.η u d.X d.s A d.f) (hb : A ≤ B) (hB : 0 < B)
    (hs : 24*(Persist.radius d.η) ≤ Fast.width d.η/4) :
    Reference a d.η d.χ u d.X d.s B (localize (field a F) d) (localize (rateField a F) d) := by
  refine ⟨h.path hv,fun _ hx => touch ha hb hB hs hx F,
    fun t ht x hx => ?_,fun t ht x hx => ?_,fun t ht x hx => ?_,
    fun t ht x hx => ?_,fun t ht x hx => ?_⟩
  · rw [local_value hx,local_value hx,field_zero,← scale_four d]
    exact hv.shift _ ht _ (in_patch hx)
  · rw [local_value hx,← square_eq a F d t x,← scale_twelve d]
    exact hv.square _ ht _ (in_patch hx)
  · exact gradient_bound hB (h.field.space _ ht _ (in_patch hx)) hx
      (hv.gradient _ ht _ (in_patch hx))
  · rw [local_value hx,local_value hx,velocity_error,← scale_twelve d]
    exact hv.speed _ ht _ (in_patch hx)
  rw [physical (h.field.space _ ht _ (in_patch hx)) hx (h.away _ ht _ (in_patch hx)),
    ← scale_sixteen_pow d]
  exact hv.residual _ ht _ (in_patch hx)

theorem on_sheets (ha : a.Valid) (hA : 0 < A) (hK : 0 < K) :
    ∃ B ≥ (1:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ χ s u X f, |χ| ≤ Spin.angle a →
      (∀ t ∈ life η, |era η s t-plateau a η| ≤ K*η^2) → Sheet a η u X s A f →
      ∃ Y Z, Reference a η χ u X s B Y Z := by
  have q := regime ha hA hK
  obtain ⟨F,h⟩ := approximation q
  obtain ⟨B,hb,hB,hv⟩ := ((eventually_ge_atTop A).and
    ((eventually_ge_atTop 1).and (h.uniform q))).exists
  refine ⟨B,hB,?_⟩
  filter_upwards [eta_small,shrink,net_iff.mp ((h.smooth q).and hv)]
    with η he hs h₀ χ s u X f hχ ht hf
  let d : Frame := ⟨η,⟨he.1,he.2.1⟩,χ,s,X,f⟩
  obtain ⟨h₁,h₂⟩ := h₀ d rfl ⟨hχ,ht,u,hf⟩
  exact ⟨_,_,reference h₁ h₂ hf hb (zero_lt_one.trans_le hB) hs⟩

end Picard
end DelayedHopf
