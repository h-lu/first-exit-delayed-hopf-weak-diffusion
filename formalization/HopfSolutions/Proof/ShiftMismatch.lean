module

public import HopfSolutions.Proof.ShiftNormalize

/-! Relative spatial derivative of the normalized mismatch in the two fields. -/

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

lemma norm_sub (hr : 0 ≤ r) (m : ℕ) (f g : ℕ → ℂ) :
    pnorm m r (f-g) ≤ pnorm m r f+pnorm m r g := by
  rw [sub_eq_add_neg]
  exact (pnorm_add hr ..).trans_eq (by simp [pnorm])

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

local notation "Q₁" => (scaled η P₀ Φ₀)
local notation "E₁" => (remainderCost a b B M₁ K₁ η)
local notation "L₁" => (5*lip a M₁)
local notation "Z₁" => (Sweep.projectCost d₀ b + Sweep.mixCost d₀ b D)

theorem relative (h : Range d₀ b D B η) (hw : ‖ξ‖ ≤ d₀.s/2) :
    Mass D₀ r₁ (L₁*(‖c₀‖/η)*pair D₀ r₁ (Q₁ ξ)+E₁) (comm Q₁ ξ) :=
  scale_estimate (mem_ball_zero_iff.mpr (hw.trans_lt (half_lt_self d₀.positive))) isOpen_ball
    (jump_hol e h) (raw e h hw) η

lemma scaled_hol (h : Range d₀ b D B η) : Hol S₀ Q₁ := by
  intro i n d
  exact ((jump_hol e h) i n d).const_mul _

lemma scaled_short (h : Range d₀ b D B η) (hw : ξ ∈ S₀) : Short D₀ (Q₁ ξ) := by
  intro i n d hd
  simp only [scaled,Pi.smul_apply,jump_short e h hw i n d hd,smul_zero]

lemma scaled_value (ξ : ℂ) : Q₁ ξ .direct 0 0 = e.mixedValue ξ := by
  rw [scaled_zero]
  rfl

lemma scaled_bound (h : Range d₀ b D B η) (hc : 0 < χ₀) (hw : ξ ∈ S₀) (i) :
    pnorm D₀ r₁ (Q₁ ξ i 0) ≤ Z₁ := by
  have hs := h.scale
  have he := hs.env.small
  have hz := mem_ball_zero_iff.mp hw
  have hr := width_pos he.1
  have h₁ := e.project_error hz hs.proj ⟨hr.le,width_eta he⟩ i
  have h₂ := e.mixed_error hs hz i
  have h₃ := (norm_sub hr.le D₀ _ _).trans (add_le_add h₁ h₂)
  simp only [Fast.residual,sub_sub_sub_cancel_right] at h₃
  change pnorm _ _ (scale η • (P₀ ξ i 0 - Φ₀ ξ 0 i 0)) ≤ _
  rw [pnorm_scale,scale_norm he.1,inv_mul_le_iff₀ (Real.rpow_pos_of_pos he.1 _),
    mul_comm,add_mul]
  apply h₃.trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by
    rw [← Real.rpow_natCast (x := η) (n := 3)]
    exact Real.rpow_le_rpow_of_exponent_ge he.1 he.2 (by norm_num))
    (Sweep.total_pos d₀ hc hs.env.bound b).le)

lemma scaled_pair (h : Range d₀ b D B η) (hc : 0 < χ₀) (hw : ξ ∈ S₀) :
    pair D₀ r₁ (Q₁ ξ) ≤ Z₁ :=
  max_le (scaled_bound e h hc hw _) (scaled_bound e h hc hw _)

end Shift
end DelayedHopf
