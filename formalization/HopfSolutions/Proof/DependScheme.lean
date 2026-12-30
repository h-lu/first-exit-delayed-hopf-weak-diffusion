module

public import HopfSolutions.Proof.DependCubic
public import HopfSolutions.Proof.TrackProblem

/-! Local continuation of already bounded fixed points of holomorphic characteristic maps. -/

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

abbrev Path := ℂ → Jet
abbrev Map := ℂ → Path → Path
variable {P : Map} {W : ℂ → Path} {Y : Set ℂ} {ε : ℝ}

def Inside (a : Data) (x y A : ℝ) (U : Path) :=
  Good (triangle a x y) U ∧ ∀ t ∈ triangle a x y, Bound (U t) A

structure Scheme (a : Data) (x y k M : ℝ) (S : Set ℂ) (P : Map) (W : ℂ → Path) : Prop where
  region : IsOpen S
  pos : 0 < M
  nn : 0 ≤ k
  good : ∀ z ∈ S, Good (triangle a x y) (W z)
  fixed : ∀ z ∈ S, EqOn (W z) (P z (W z)) (triangle a x y)
  mixed : ∀ z ∈ S, ∀ w ∈ S, ∀ t ∈ triangle a x y, Bound (P z (W w) t) M
  cont : ∀ z ∈ S, ∀ U, Inside a x y (M+1) U → ∀ i n d,
    ContinuousOn (fun t => P z U t i n d) (triangle a x y)
  half : ∀ z ∈ S, ∀ U V, Inside a x y (M+1) U → Inside a x y (M+1) V →
    ∀ D ≥ (0:ℝ), Near a x y k D U V → Near a x y k (D/2) (P z U) (P z V)
  hol : ∀ Y ⊆ S, IsOpen Y → ∀ Q : ℂ → Path, (∀ z ∈ Y, Inside a x y (M+1) (Q z)) →
    (∀ t ∈ triangle a x y, Hol Y (fun z => Q z t)) →
    ∀ t ∈ triangle a x y, Hol Y (fun z => P z (Q z) t)

namespace Scheme
variable (h : Scheme a x y k M S P W)
include h

lemma small (hz : z ∈ S) : Inside a x y M (W z) := by
  refine ⟨h.good z hz,fun t ht => ?_⟩
  rw [h.fixed z hz ht]
  exact h.mixed z hz z hz t ht

lemma reserve (hz : z ∈ S) : Inside a x y (M+1) (W z) :=
  ⟨h.good z hz,fun t ht => ((h.small hz).2 t ht).mono (le_add_of_nonneg_right zero_le_one)⟩

lemma residual (hz : z ∈ S) (hp : 0 < ε) :
    ∃ Y ⊆ S, IsOpen Y ∧ z ∈ Y ∧ ∀ w ∈ Y, Near a x y k ε (P w (W z)) (W z) := by
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp h.region z hz
  have hm := h.pos
  let ρ := min (r/4) (ε/(M/(r/4)))
  have hρ : 0 < ρ := by unfold ρ; positivity
  have ht : ρ ≤ r/4 := min_le_left ..
  have hi : closedBall z (r/2) ⊆ S := (closedBall_subset_ball (half_lt_self hr)).trans hs
  have hh := h.hol S Subset.rfl h.region (fun _ => W z) (fun _ _ => h.reserve hz)
    (fun _ _ _ _ _ => differentiableOn_const _)
  refine ⟨ball z ρ,(ball_subset_ball (by linarith : ρ ≤ r)).trans hs,isOpen_ball,
    mem_ball_self hρ,fun w hw t h₀ i n d => ?_⟩
  have ha : Factor.Bound (fun v => P v (W z) t i n d) z (r/2) (M*sqTail n) :=
    ⟨((hh t h₀ i n d).analyticOnNhd h.region).mono hi,fun v hv => h.mixed v (hi hv) z hz t h₀ i n d⟩
  have hw' := mem_ball.mp hw
  have hd := ha.lip (by positivity : 0 < r/4) (by linarith : r/4+ρ ≤ r/2)
    (mem_closedBall.mpr hw'.le) (mem_closedBall_self hρ.le)
  rw [dist_eq_norm,← h.fixed z hz h₀] at hd
  have he := (le_div_iff₀ (by positivity : 0 < M/(r/4))).mp
    (hw'.le.trans (min_le_right ..))
  apply hd.trans
  rw [show M*sqTail n/(r/4)*dist w z = dist w z*(M/(r/4))*sqTail n by ring]
  exact mul_le_mul_of_nonneg_right (he.trans (le_mul_of_one_le_right hp.le
    (pace_one h.nn h₀.1))) (sqTail_pos n).le

end Scheme

end Dependence
end DelayedHopf
