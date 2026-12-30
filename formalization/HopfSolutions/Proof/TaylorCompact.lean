module

public import HopfSolutions.Proof.TaylorAlgebra

/-! Uniform radii and bounds near compact parameter sets. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Taylor

open Growth


theorem uniform_zone {E : Type*} [PseudoMetricSpace E] {S : Set E} (hs : IsCompact S)
    {P : E → ℝ → Prop} (mono : ∀ x B C, B ≤ C → P x B → P x C)
    (zone : ∀ x ∈ S, ∃ B > (0:ℝ), ∀ᶠ y in 𝓝 x, P y B) :
    ∃ r B : ℝ, 0 < r ∧ 0 < B ∧ ∀ x ∈ S, ∀ y, dist y x ≤ r → P y B := by
  refine hs.induction_on (p := fun U => ∃ r B : ℝ, 0 < r ∧ 0 < B ∧
      ∀ x ∈ U, ∀ y, dist y x ≤ r → P y B) ?_ ?_ ?_ ?_
  · exact ⟨1,1,zero_lt_one,zero_lt_one,by simp⟩
  · intro s t h ih
    obtain ⟨r,B,hr,hB,hb⟩ := ih
    exact ⟨r,B,hr,hB,fun _ hx => hb _ (h hx)⟩
  · intro s t ih ih'
    obtain ⟨r,B,hr,hB,hb⟩ := ih
    obtain ⟨s,C,hS,hC,hc⟩ := ih'
    refine ⟨min r s,max B C,lt_min hr hS,lt_max_of_lt_left hB,?_⟩
    rintro x (hx|hx) y hy
    · exact mono _ _ _ (le_max_left ..) (hb x hx y (le_min_iff.mp hy).1)
    exact mono _ _ _ (le_max_right ..) (hc x hx y (le_min_iff.mp hy).2)
  · intro x hx
    obtain ⟨B,hB,h⟩ := zone x hx
    obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp h
    refine ⟨Metric.ball x (r/2),mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (half_pos hr)),
      r/2,B,half_pos hr,hB,?_⟩
    intro y hy z hz
    exact he ((dist_triangle z y x).trans_lt
      ((add_lt_add_of_le_of_lt hz (Metric.mem_ball.mp hy)).trans_eq (add_halves _)))

end Taylor
end DelayedHopf
