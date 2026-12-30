module

public import HopfSolutions.Proof.OscNearGap

/-! Uniform derivative of the holomorphic clock near its minimum. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Oscillation

open Tracks Spectral Passage Growth Dependence Shift
variable {a : Data} {b : Setup} {η χ χ₀ δ γ ε A B C D K M L H R r s t x y k : ℝ}
variable {ξ z w c : ℂ} {m d j l₀ : ℕ} {i : Channel} {n : ℤ} {X : Space} {F : Frame}
variable {P Q J V : Jet} {U W : ℂ → Jet} {I : Set ℝ} {S : Set ℂ} {G : Trace}
variable {p q l : ℕ → ℤ → ℂ} {f g : ℕ → ℂ}

open Metric
variable {ρ ν θ h G₁ τ : ℝ}

def slopeCost (C₀ H s : ℝ) := increment C₀ H + Factor.curve 1 (s/2) + (1/(s/4))/(s/8)

lemma slopeCost_pos {C₀ : ℝ} (hc : 0 ≤ C₀) (hh : 0 < H) (hs : 0 < s) :
    0 < slopeCost C₀ H s := by
  unfold slopeCost increment Factor.curve
  positivity

variable {C₀ : ℝ} {Λ : Cover}
open Sweep
variable {A₀ : Waves} {W₀ : Space → Factors} {v : Quad} {u₀ : Trajectory}
variable {h₀ g₀ : ℝ} {d₀ : Settings a χ₀ h₀ g₀}
variable (e : Family d₀ b η χ B X u₀ A₀ W₀ v)
local notation "F₀" => (frame a b η χ X)
local notation "T₀" => (triangle a (Frame.left F₀) (Frame.right F₀))
local notation "S₀" => (ball (0:ℂ) d₀.s)
local notation "m₀" => (bigDegree b η)
local notation "r₀" => (b.Rstar*η)
variable {V₀ : Variations}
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
local notation "K₁" => (4/d₀.s)

local notation "Q₁" => (scaled η P₀ Φ₀)
local notation "E₁" => (remainderCost a b B M₁ K₁ η)
local notation "L₁" => (5*lip a M₁)
local notation "Z₁" => (Sweep.projectCost d₀ b + Sweep.mixCost d₀ b D)

variable (geo : Geometry a b η C₀ H R)
local notation "N₁" => (nearRadius η)
local notation "τ₁" => (nearRate η)
local notation "X₁" => (sublevel a η (C₀*η*DelayedHopf.L η))
local notation "Y₁" => (localUpper a b η χ u₀ X)

lemma delta_disk : Factor.Bound (delta a η X) 0 (d₀.s/2) 1 := by
  have hh := closedBall_subset_ball (x := (0:ℂ)) (half_lt_self d₀.positive)
  exact ⟨fun _ hw => e.board.analytic (mem_ball_zero_iff.mp (hh hw)),
    fun _ hw => (le_min_iff.mp (d₀.displaced e.board (mem_ball_zero_iff.mp (hh hw)))).1⟩

lemma delta_lip (hξ : ‖ξ‖ ≤ d₀.s/8) :
    ‖deriv (delta a η X) ξ-deriv (delta a η X) 0‖ ≤
      (1/(d₀.s/4))/(d₀.s/8)*‖ξ‖ := by
  have hp := d₀.positive
  have ht := delta_disk e
  have h₀ : Factor.Bound (deriv (delta a η X)) 0 (d₀.s/4) (1/(d₀.s/4)) := by
    refine ⟨(ht.mono (by linarith : d₀.s/4 ≤ d₀.s/2)).an.deriv,fun w hw => ?_⟩
    exact ht.deriv (by positivity) (by linarith only [mem_closedBall.mp hw])
  have hh := h₀.lip (show 0 < d₀.s/8 by positivity) (s := d₀.s/8) (by linarith)
    (mem_closedBall_zero_iff.mpr hξ) (mem_closedBall_self (by positivity))
  rwa [dist_zero_right,dist_eq_norm] at hh

include geo

lemma delta_at (hx : X ∈ X₁) (hs : √η ≤ d₀.s/8) :
    ‖deriv (delta a η X) 0‖ ≤
      (increment C₀ H+Factor.curve 1 (d₀.s/2))*√η*DelayedHopf.L η := by
  have he := geo.small.1
  have hp := d₀.positive
  have ha := geo.sqrt_change hx
  have hξ : |√η| < d₀.s := by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; linarith
  have h₁ : ‖delta a η X (√η)‖ ≤ increment C₀ H*η*DelayedHopf.L η := by
    rw [e.real_delta hξ,Complex.norm_real,Real.norm_eq_abs]
    unfold gap at ha
    rwa [sub_sub_sub_cancel_right] at ha
  have hv := (delta_disk e).taylor (half_pos hp) (z := ((√η:ℝ):ℂ))
    (mem_closedBall_zero_iff.mpr (by rw [Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]; linarith))
  rw [delta_zero,sub_zero,sub_zero,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt he.le] at hv
  have ht := norm_sub_le (delta a η X (√η)) (delta a η X (√η)-deriv (delta a η X) 0 * ((√η:ℝ):ℂ))
  rw [sub_sub_cancel,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)] at ht
  have hk : 0 ≤ Factor.curve 1 (d₀.s/2)*η := by unfold Factor.curve; positivity
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr he)
  rw [mul_right_comm _ (DelayedHopf.L η),mul_assoc _ (√η) (√η),Real.mul_self_sqrt he.le]
  linarith only [ht,hv,h₁,le_mul_of_one_le_right hk geo.log]

lemma gamma (hx : X ∈ X₁) (hs : √η ≤ d₀.s/8) (hξ : ‖ξ‖ ≤ N₁) :
    ‖c₀‖ ≤ slopeCost C₀ H d₀.s*√η*DelayedHopf.L η := by
  have ht := hξ.trans geo.radius_le
  have hp := d₀.positive
  have h₁ := delta_lip e (ht.trans hs)
  have h₂ := norm_le_norm_sub_add c₀ (deriv (delta a η X) 0)
  have hh := (mul_le_mul_of_nonneg_left ht (show 0 ≤ (1/(d₀.s/4))/(d₀.s/8) by positivity)).trans
    (le_mul_of_one_le_right (by positivity) geo.log)
  unfold slopeCost
  linarith only [h₁,h₂,hh,delta_at e geo hx hs]

end Oscillation
end DelayedHopf
