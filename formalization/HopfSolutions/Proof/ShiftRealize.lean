module

public import HopfSolutions.Proof.ShiftCompare

/-! Realization of the common-disk trajectory at twice the required polynomial radius. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Shift

open Tracks Spectral Passage Growth Dependence Recenter
variable {a : Data} {b : Setup} {η χ χ₀ δ γ ε A B C D K M L H R r s t x y k : ℝ}
variable {ξ z w c : ℂ} {m d j : ℕ} {i : Channel} {n : ℤ} {X : Space} {F : Frame}
variable {P Q J V : Jet} {U W : ℂ → Jet} {I : Set ℝ} {S : Set ℂ} {G : Trace}
variable {p q l : ℕ → ℤ → ℂ} {f g : ℕ → ℂ}

variable {Y Z : ℝ → Jet} {T : ℝ} {π₀ : Channel → ℤ → ℂ}

open Sweep Metric
variable {A₀ : Waves} {W₀ : Space → Factors} {v : Quad} {u₀ : Trajectory}
variable {h₀ g₀ : ℝ} {d₀ : Settings a χ₀ h₀ g₀}
variable (e : Family d₀ b η χ B X u₀ A₀ W₀ v)
local notation "F₀" => (frame a b η χ X)
local notation "T₀" => (triangle a (Frame.left F₀) (Frame.right F₀))
local notation "S₀" => (ball (0:ℂ) d₀.s)
local notation "m₀" => (bigDegree b η)
local notation "r₀" => (b.Rstar*η)
include e

local notation "D₀" => (smallDegree η)
local notation "z₀" => ((Fast.tip a b η χ X:ℝ):ℂ)
local notation "U₀" => (fun w => e.U w z₀)
local notation "P₀" => (fun w => Fast.projection a b η χ X (e.U w))
local notation "c₀" => (deriv (delta a η X) ξ)
local notation "s₀" => (Initial.sectionTime a η (z₀+delta a η X ξ))

open Fast
local notation "Φ₀" => (fun w => fastSolution a b η χ X w (e.U w))
local notation "A₁" => (b.ball/2*Real.sqrt η)
local notation "C₁" => (Fast.rateCost a D*Real.sqrt η)
local notation "M₁" => (Fast.cubicCost χ₀)
local notation "H₁" => (η^2*Fast.forcingCost a)
local notation "r₁" => (Fast.width η)
local notation "T₁" => (Fast.terminal η)
local notation "G₁" => (model a η χ X z₀ ξ)
local notation "J₁" => (jump P₀ Φ₀)
local notation "K₁" => (2/d₀.s)

lemma slope_cost (hw : ‖ξ‖ ≤ d₀.s/2) : ‖c₀‖ ≤ 4/d₀.s := by
  have h : DifferentiableOn ℂ (delta a η X) S₀ :=
    fun _ h => (e.board.analytic (mem_ball_zero_iff.mp h)).differentiableAt.differentiableWithinAt
  have hh : ∀ w ∈ S₀, ‖delta a η X w‖ ≤ 1 :=
    fun _ h => (le_min_iff.mp (d₀.displaced e.board (mem_ball_zero_iff.mp h))).1
  have hp := d₀.positive
  have hB : Factor.Bound (delta a η X) 0 (3*d₀.s/4) 1 := by
    have hs := closedBall_subset_ball (show 3*d₀.s/4 < d₀.s by linarith)
      (x := (0:ℂ))
    exact ⟨fun _ h₀ => h.analyticOnNhd isOpen_ball _ (hs h₀),fun _ h₀ => hh _ (hs h₀)⟩
  have hb := hB.deriv (z := ξ) (show 0 < d₀.s/4 by positivity) (by
    rw [dist_zero_right]; linarith)
  exact hb.trans_eq (by ring)

lemma twice (h : Scales d₀ b D η) (hr : 2*r₁ ≤ a.σ/8) (ht : 2*r₁ ≤ η) (hw : ξ ∈ S₀) :
    Small G₁ D₀ (2*r₁) T₁ (heatCost a) C₁ M₁ H₁ A₁ (P₀ ξ) := by
  have hz := mem_ball_zero_iff.mp hw
  have hc := (e.slice hz).phase
  have hp := width_pos h.env.small.1
  have hp' := mul_pos (by norm_num : (0:ℝ)<2) hp
  have hm : Mesh η (2*r₁) := h.mesh.trans
    (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg η))
  have hh := h.env.admissible (e.vertex_bound hz) hc hp' hm
    (Fast.forcing_pos h.env.valid).le (fun i => Modulated.supply_size h.env.valid
      (hz.le.trans d₀.small) ⟨hp'.le,hr⟩ X i D₀)
  have hi := e.projected hz h.proj ⟨hp'.le,ht⟩
  exact ⟨hh,fun i => (hi.bound i).le (by
    linarith only [mul_le_mul_of_nonneg_right h.size (Real.sqrt_nonneg η)]),h.force,h.shrink⟩

lemma gain (hw : ξ ∈ S₀) : ∃ A, Gain 2 (P₀ ξ) A := by
  have h := e.slice (mem_ball_zero_iff.mp hw)
  obtain ⟨A,hA,ha⟩ := h.sol.decay
  have hp := ha _ (axis h.room.valid e.contains)
  refine ⟨A,fun i n d => ?_⟩
  by_cases hd : d ≤ D₀
  · simpa only [Fast.projection,truncate,ite_eq_left hd] using hp i n d
  simpa [Fast.projection,truncate,hd] using mul_nonneg hA (Cells.sqTail_pos n).le

lemma orbit (h : Scales d₀ b D η) (hr : 2*r₁ ≤ a.σ/8) (ht : 2*r₁ ≤ η) :
    Orbit a η χ X z₀ S₀ D₀ (2*r₁) T₁ (heatCost a) C₁ M₁ H₁ A₁ P₀ Φ₀ :=
  ⟨h.env.valid,h.env.small.1,isOpen_ball,
    fun _ hw => (mem_ball_zero_iff.mp hw).trans_le d₀.small,
    fun _ hw => (e.board.analytic (mem_ball_zero_iff.mp hw)).differentiableAt,
    fun _ hw => gain e hw,fun _ hw => solution (twice e h hr ht hw),
    fun _ hs => e.fast_hol h hs⟩

end Shift
end DelayedHopf
