module

public import HopfSolutions.Proof.OscSlope

/-! Oscillation relative to the weighted maximum near the minimum of the arrival time. -/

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

lemma near_step (he : 0 < η) (hl : 0 < DelayedHopf.L η) (d : ℕ) (L K : ℝ) :
    Fast.width η*(1/(nearRadius η/((depth d:ℝ)+1)) +
      L*(K*√η*DelayedHopf.L η/η)) ≤ stepCost d L K*nearRate η := by
  have hp := Real.sqrt_pos.mpr he
  have hh := Real.mul_self_sqrt he.le
  have hv : η/√η = √η := (div_eq_iff hp.ne').mpr hh.symm
  rw [Fast.width_eq he,step_rate he,nearRadius]
  calc
    _ = (((depth d:ℝ)+1)*(η/√η)+L*K*√η)*(η^(1/4:ℝ)*DelayedHopf.L η) := by
      field_simp
      <;> ring
    _ ≤ _ := by
      rw [hv,stepCost]
      have hx : 0 ≤ ((depth d:ℝ)+1)*√η*(η^(1/4:ℝ)*DelayedHopf.L η) := by positivity
      linarith only [hx]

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

local notation "G₂" => (slopeCost C₀ H d₀.s)
local notation "C₂" => (stepCost d L₁ G₂)
local notation "M₂" => (cost d K*Real.exp (a.p*increment C₀ H))
local notation "W₂" => (2*factor C₂ M₂)
local notation "b₂" => (Real.exp (-b.Kstar)*k)
include geo

lemma near_values (q : Shift.Range d₀ b D B η) (hn : Named a b η χ u₀)
    (ht : Atlas a b η χ u₀ d r K Λ) (hr : √η ≤ r) (hs : √η ≤ d₀.s/8)
    (hx : X ∈ X₁) (hq : Factor.Maximum a b η χ u₀ .mixed) (hb : 0 ≤ qStar a b η χ u₀ .mixed) :
    ∀ ξ ∈ closedBall (0:ℂ) N₁, ‖e.mixedValue ξ‖ ≤ M₂*Y₁ := by
  have h₀ := geo.radius_le
  have hw := h₀.trans_lt (show √η < d₀.s by linarith [d₀.positive])
  obtain ⟨x,j,_,h⟩ := product_on e q hn ht (h₀.trans hr) geo.radius_pos hw
  obtain ⟨y,hy,hu⟩ := h.diameter geo.radius_pos
  obtain ⟨h₁,h₂⟩ := geo.local_change hx hy
  have h₃ : X+(y:Space) ∈ sublevel a η (3*b.g₀/2) :=
    Clock.sublevel_mono a η (by linarith only [geo.positive]) h₁
  intro w hw'
  apply (hu w (mem_closedBall_zero_iff.mp hw')).trans
  rw [real_value e q hn (hy.trans_lt hw) h₃,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (compare_upper geo.valid geo.small.1 hq h₁ (abs_le.mp h₂).2 hb) (cost_pos d ht.pos).le

theorem near (q : Shift.Range d₀ b D B η) (hn : Named a b η χ u₀)
    (hc : 0 < χ₀) (hv : Agrees a b η χ u₀ V₀)
    (ht : Atlas a b η χ u₀ d r K Λ) (hr : √η ≤ r) (hs : √η ≤ d₀.s/8)
    (hx : X ∈ X₁) (hq : Factor.Maximum a b η χ u₀ .mixed)
    (hk : 0 < k) (hb : k*η^((d:ℝ)/2) ≤ qStar a b η χ u₀ .mixed)
    (hh : Room η b₂ C₂ Z₁ E₁ d) :
    ‖(signal a b η χ u₀ X).1‖ ≤ Y₁ ∧
      V₀ η χ u₀ X ≤ W₂*η^(3/4:ℝ)*DelayedHopf.L η*Y₁ := by
  have he := geo.small.1
  have h₀ := d₀.positive
  have hu : 0 ≤ qStar a b η χ u₀ .mixed := le_trans (by positivity) hb
  have ha := upper_floor geo.valid geo.small
    (geo.least |> fun h => Clock.gap_nonneg h ((Clock.sublevel_iff ..).mp hx).1) hk hb
  have hp : 0 ≤ Y₁ := le_trans (by positivity) ha
  have ht' : X+((0:ℝ):Space) ∈ sublevel a η (3*b.g₀/2) := by
    simpa using Clock.sublevel_mono a η (by linarith only [geo.positive] :
      b.g₀ ≤ 3*b.g₀/2) e.near
  have hG := slopeCost_pos geo.height geo.curve h₀
  have hg : 0 ≤ G₂*√η*DelayedHopf.L η := mul_nonneg (by positivity) geo.log_pos.le
  have hm := mul_pos (cost_pos d ht.pos) (Real.exp_pos (a.p*increment C₀ H))
  have hl := lip_pos a (cubic_pos hc.le).le
  have hC := stepCost_pos d (show 0 ≤ L₁ by positivity) hG.le
  have hR := geo.radius_pos
  have h₁ := control e q hc hv ht' (R := N₁)
    (by rw [abs_zero]; linarith only [hs,geo.radius_le,h₀])
    hm.le hg (near_values e geo q hn ht hr hs hx hq hu)
    (fun w hw => gamma e geo hx hs (mem_closedBall_zero_iff.mp hw))
    hh ha hp hC.le (h := N₁/((depth d:ℝ)+1)) (by positivity)
    (mul_div_cancel₀ _ (by positivity)).le geo.rate_mem
    (near_step he geo.log_pos d L₁ G₂)
  refine ⟨upper hq e.near,?_⟩
  simpa only [nearRate,AddCircle.coe_zero,add_zero,mul_assoc] using h₁

end Oscillation
end DelayedHopf
