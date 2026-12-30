module

public import HopfSolutions.Proof.DependCubic

/-! Normal convergence of derivatives from bounded pointwise convergence. -/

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
variable {ι : Type*} {l : Filter ι} {I : Set ℝ} {h : ℂ → ℂ}

lemma derivative_limit [l.IsCountablyGenerated] {F : ι → ℂ → ℂ}
    (ho : IsOpen S) (hz : z ∈ S)
    (ha : ∀ᶠ j in l, DifferentiableOn ℂ (F j) S)
    (hb : ∀ᶠ j in l, ∀ ξ ∈ S, ‖F j ξ‖ ≤ K)
    (ht : ∀ ξ ∈ S, Tendsto (fun j => F j ξ) l (𝓝 (h ξ))) :
    Tendsto (fun j => deriv (F j) z) l (𝓝 (deriv h z)) := by
  apply tendsto_of_subseq_tendsto
  intro ns hn
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ho z hz
  have hk : 0 < max 1 K := lt_max_of_lt_left zero_lt_one
  have hi : closedBall z (r/2) ⊆ S := (closedBall_subset_ball (half_lt_self hr)).trans hs
  obtain ⟨φ,g,hφ,hg⟩ := Factor.compact_disk (F := F ∘ ns) (c := z) (r := r/4) (s := r/4)
    hk (by positivity) (by linarith : r/4+r/4 ≤ r/2) (by
      filter_upwards [hn.eventually ha,hn.eventually hb] with n hh hv
      exact ⟨(hh.analyticOnNhd ho).mono hi,fun _ h' => le_max_of_le_right (hv _ (hi h'))⟩)
  refine ⟨φ,?_⟩
  have hp : 0 < r/4 := by positivity
  have hj : ball z (r/4) ⊆ S := (ball_subset_ball (by linarith : r/4 ≤ r)).trans hs
  have hh := hg.mono ball_subset_closedBall
  have he : h =ᶠ[𝓝 z] g := by
    filter_upwards [ball_mem_nhds z hp] with y hy
    exact tendsto_nhds_unique (((ht y (hj hy)).comp hn).comp hφ.tendsto_atTop)
      (hh.tendsto_at hy)
  rw [he.deriv_eq]
  exact (hh.tendstoLocallyUniformlyOn.deriv
    (((hn.comp hφ.tendsto_atTop).eventually ha).mono fun j hj' => hj'.mono hj)
    isOpen_ball).tendsto_at (mem_ball_self hp)

end Dependence
end DelayedHopf
