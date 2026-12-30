module

public import HopfSolutions.Proof.ShiftRange

/-! The spatial comparison for the unnormalized jump, including both endpoint errors. -/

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

lemma raw (h : Range d₀ b D B η) (hw : ‖ξ‖ ≤ d₀.s/2) :
    Mass D₀ r₁ (5*(totalError a b B M₁ K₁ η + ‖c₀‖/η*(lip a M₁*pair D₀ r₁ (J₁ ξ))))
      (comm J₁ ξ) := by
  have hs := h.scale
  have hξ := hw.trans_lt (half_lt_self d₀.positive)
  have h₀ : ξ ∈ S₀ := mem_ball_zero_iff.mpr hξ
  have ha := hs.env.valid
  have he := hs.env.small
  have hp := d₀.positive
  have hc : 0 ≤ K₁ := by positivity
  have hm := (cubic_pos hs.env.phase).le
  have hr := width_pos he.1
  have o := orbit e hs h.room h.spare
  have hu := e.small hs hξ
  have hb : Fast.Budget D₀ r₁ A₁ (P₀ ξ) :=
    ⟨short_trunc _ _,fun i => (hu.init i).le (by linarith only [h.size.1])⟩
  have hf := first_bound e h hw
  have hd := o.entry_bound h₀ e.proj_hol hb hu.toConditions hf
  have hl := last_nn ha hm hc he.1
  have hg := discarded_nn ha hm he.1
  have hP := pair_nn hr.le D₀ (J₁ ξ)
  have hv : 0 ≤ ‖c₀‖/η*(lip a M₁*pair D₀ r₁ (J₁ ξ)) :=
    mul_nonneg (div_nonneg (norm_nonneg _) he.1.le) (mul_nonneg (lip_pos _ hm).le hP)
  apply o.compare h₀ (fun _ _ => short_trunc _ _) hu.toConditions h.mode h.cubic h.room
  · apply hd.le
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg he.1.le]
    exact add_le_add (by unfold totalError; linarith only [hl,hg])
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (price_le h) hP)
        (div_nonneg (norm_nonneg _) he.1.le))
  · apply (edge_le ha he hs.mesh hm h.size).trans
    apply mul_le_mul_of_nonneg_left _ (margin_pos ha).le
    unfold totalError
    linarith only [hf.nn,hl,hv]
  apply (last_le ha he (slope_cost e hw) hm h.size h.rate).trans
  apply mul_le_mul_of_nonneg_right _ (weight_pos ..).le
  unfold totalError
  linarith only [hf.nn,hg,hv]

lemma jump_hol (h : Range d₀ b D B η) : Hol S₀ J₁ := by
  have hu := e.fast_hol h.scale (left_mem_Icc.mpr (terminal_nn η))
  exact fun i n d => (e.proj_hol i n d).sub (hu i n d)

lemma jump_short (h : Range d₀ b D B η) (hw : ξ ∈ S₀) : Short D₀ (J₁ ξ) :=
  ((orbit e h.scale h.room h.spare).jump_budget hw (short_trunc _ _)
    (width_pos h.scale.env.small.1).le).cut

end Shift
end DelayedHopf
