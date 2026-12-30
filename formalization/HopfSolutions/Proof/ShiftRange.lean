module

public import HopfSolutions.Proof.ShiftPrices

/-! Uniform smallness requirements on the fast scale. -/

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
local notation "K₁" => (4/d₀.s)

structure Range (d₀ : Settings a χ₀ h₀ g₀) (b : Setup) (D B η : ℝ) : Prop where
  scale : Scales d₀ b D η
  ready : Recenter.Ready d₀ b η B
  room : 2*(Fast.width η) ≤ a.σ/8
  spare : 2*(Fast.width η) ≤ η
  size : (b.ball/2*√η) ∈ Icc 0 1
  rate : (Fast.rateCost a D*√η) ≤ 1
  mode : (Fast.rateCost a D*√η) ≤ margin a/2
  cubic : M₁*(3*(b.ball/2*√η)^2) ≤ margin a/8

omit e in
lemma ranges (ha : a.Valid) (hb : 0 < b.ball)
    (hs : ∀ᶠ η in 𝓝[>] (0:ℝ), Scales d₀ b D η)
    (hq : ∀ᶠ η in 𝓝[>] (0:ℝ), Recenter.Ready d₀ b η B) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), Range d₀ b D B η := by
  have hp := margin_pos ha
  have hh := ha.σ_pos
  have ht (k : ℝ) : Tendsto (fun η : ℝ => k*Real.sqrt η) (𝓝[>] 0) (𝓝 0) := by
    simpa using Fast.sqrt_zero.const_mul k
  have hf : Tendsto (fun η : ℝ => M₁*(3*(b.ball/2*Real.sqrt η)^2)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((ht (b.ball/2)).pow 2).const_mul 3).const_mul M₁
  filter_upwards [hs,hq,width_zero.eventually (ge_mem_nhds (by positivity : 0 < a.σ/16)),
    quarter_zero.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    (ht (b.ball/2)).eventually (ge_mem_nhds zero_lt_one),
    (ht (rateCost a D)).eventually (ge_mem_nhds (lt_min zero_lt_one (half_pos hp))),
    hf.eventually (ge_mem_nhds (by positivity : 0 < margin a/8))]
      with η h q h₁ h₂ h₃ h₄ h₅
  refine ⟨h,q,by linarith only [h₁],?_,⟨by positivity,h₃⟩,
    (le_min_iff.mp h₄).1,(le_min_iff.mp h₄).2,h₅⟩
  rw [width_eq h.env.small.1]
  linarith only [mul_le_mul_of_nonneg_left h₂ h.env.small.1.le]

lemma first_bound (h : Range d₀ b D B η) (hw : ‖ξ‖ ≤ d₀.s/2) :
    Mass D₀ r₁ (error a b η B K₁) (firstError a η χ X z₀ ξ D₀ P₀) := by
  have hh := mem_ball_zero_iff.mpr (hw.trans_lt (half_lt_self d₀.positive))
  exact Mass.narrow ⟨(width_pos h.scale.env.small.1).le,by linarith only [h.spare]⟩
    (translated e h.ready hh h.scale.proj (slope_cost e hw))

omit e in
lemma price_le (h : Range d₀ b D B η) :
    price a C₁ M₁ A₁ ≤ lip a M₁ := by
  have h₁ := h.rate
  have h₂ := pow_le_one₀ h.size.1 h.size.2 (n := 2)
  have h₃ := cubic_pos h.scale.env.phase
  unfold price lip
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ h₃.le]

end Shift
end DelayedHopf
