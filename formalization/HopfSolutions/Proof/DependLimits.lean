module

public import HopfSolutions.Proof.FactorDisk
public import HopfSolutions.Proof.ArcAnalyticIntegral
public import HopfSolutions.Proof.TrackProduct

/-! Pointwise limits and integration of bounded holomorphic families on open sets. -/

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

lemma limit {F : ℕ → ℂ → ℂ} {h : ℂ → ℂ} (hS : IsOpen S)
    (ha : ∀ j, DifferentiableOn ℂ (F j) S)
    (hb : ∀ j, ∀ ξ ∈ S, ‖F j ξ‖ ≤ K)
    (ht : ∀ ξ ∈ S, Tendsto (fun j => F j ξ) atTop (𝓝 (h ξ))) :
    DifferentiableOn ℂ h S := by
  intro ξ hz
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp hS ξ hz
  have hk : 0 < max 1 K := lt_max_of_lt_left zero_lt_one
  have hi : closedBall ξ (r/2) ⊆ S := (closedBall_subset_ball (half_lt_self hr)).trans hs
  obtain ⟨φ,g,hφ,hg⟩ := Factor.compact_disk (F := F) (c := ξ) (r := r/4) (s := r/4) hk
    (by positivity) (by linarith : r/4+r/4 ≤ r/2) (Eventually.of_forall fun j =>
      ⟨((ha j).analyticOnNhd hS).mono hi,fun _ h => le_max_of_le_right (hb j _ (hi h))⟩)
  have hr₀ : 0 < r/4 := by positivity
  have hj : ball ξ (r/4) ⊆ S := (ball_subset_ball (by linarith : r/4 ≤ r)).trans hs
  have hh := hg.mono ball_subset_closedBall
  have hd := hh.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun j => (ha (φ j)).mono hj) isOpen_ball
  have he : EqOn h g (ball ξ (r/4)) := fun z h => tendsto_nhds_unique
    ((ht z (hj h)).comp hφ.tendsto_atTop) (hh.tendsto_at h)
  exact ((hd.congr he).differentiableAt (ball_mem_nhds ξ hr₀)).differentiableWithinAt

lemma integral {f : ℂ → ℝ → ℂ} (hS : IsOpen S) (hxy : x ≤ y)
    (ha : ∀ t ∈ Icc x y, DifferentiableOn ℂ (fun ξ => f ξ t) S)
    (hc : ∀ ξ ∈ S, ContinuousOn (f ξ) (Icc x y))
    (hb : ∀ ξ ∈ S, ∀ t ∈ Icc x y, ‖f ξ t‖ ≤ K) :
    DifferentiableOn ℂ (fun ξ => ∫ t in x..y, f ξ t) S := by
  simp_rw [intervalIntegral.integral_of_le hxy]
  refine Arc.diff_average (b := fun _ => K) hS (fun ξ hz => (hc ξ hz).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self) (integrableOn_const (by simp)) ?_ ?_
  · exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ha t (Ioc_subset_Icc_self ht)
  exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht ξ hz => hb ξ hz t (Ioc_subset_Icc_self ht)

end Dependence
end DelayedHopf
