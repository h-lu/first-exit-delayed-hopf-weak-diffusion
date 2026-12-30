module

public import HopfSolutions.Proof.PeakTimes

/-! The observation interval fits between the entrance section and all regular vertices. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Peak

open Tracks Spectral Passage Growth
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X : Space} {u : Trajectory} {i : Channel} {j n : ℤ} {d m : ℕ} {S : Finset ℤ}
variable {P Q J W : Jet} {U V : ℝ → Jet} {I : Set ℝ} {f g : ℕ → ℂ}

open Fast Band
variable {T₁ ε δ H L₀ A₀ B₀ K₀ : ℝ} {ζ : ℂ} {F : Fast.System}
variable {Y Z : ℝ → Jet} {q : ℝ → ℂ}
variable {α β₀ γ e d₀ d₁ v₀ : ℝ} {ξ ζ₀ z₀ z₁ c₀ c₁ : ℂ}
variable {V₀ : Variations} {I₀ : Set ℝ} {S₀ : Finset ℤ}

open Amplify
variable {Z h h₀ g₀ C C₀ C₁ C₅ B₁ K₁ M₁ D₀ ρ₀ ι : ℝ}
variable {C₆ : Covers}

open Saturate
variable {H₀ L₁ Δ t₀ h₁ κ : ℝ}
variable {A₀' : Waves} {j₁ j₂ : ℕ}
local notation "m₁" => (smallDegree η)
local notation "r₁" => (Fast.width η)
local notation "T₀" => (Fast.terminal η)
local notation "F₀" => (Fast.actual a b η χ X)
local notation "s₁" => (fromVertex a b η χ X)
local notation "P₀" => (plateau a η)
local notation "A₁" => (K*Real.sqrt η)
local notation "Z₁" => (Amplify.origin a b η χ u X)
local notation "Z₂" => (Logistic.model a.p P₀ χ Z₁)
local notation "V₃" => (fun t => single (Z₂ t))
local notation "C₁'" => (Amplify.price₀ a K M)
local notation "C₂" => (Spin.cond a*Spin.boundCost a K M v)
local notation "C₃" => (Spin.powerPrice a K M v)
local notation "a₁" => (η^(8/3:ℝ))
local notation "A₂" => (‖Prod.fst (signal a b η χ u X)‖)
local notation "w₁" => (Logistic.ray a.p (a₁*A))
local notation "q₁" => (Logistic.seed a b η χ u X)
local notation "w₂" => (Logistic.ray a.p q₁)
local notation "t₁" => (thresholdTime a b η χ u X v)
local notation "D₁" => (fun s => Logistic.weight P₀ (‖Z₂ s‖^2))
local notation "J₁" => (Start a b η χ X S m₁ r₁ K A₁ K (η^2*K) A₁ x P V Z₁ (a₁*A) (Amplify.fee a M*η^α))
local notation "g₁'" => (Spin.Stage a b η χ u X V₀ K M v α x T P V S U)
local notation "V₁" => (fun t => Patch.draw m₁ (N a η) X (U t))
local notation "P₁" => (Fast.selected a b η χ u X)
local notation "S₁" => (Fast.solution a b η χ u X)
local notation "X₀" => (X ∈ sublevel a η b.g₀)
local notation "I₀'" => (Input a b η χ u X V₀ K P₁ S₁)
local notation "J₂" => (Patch.Ready a b K (Saturate.bound a K) D H C η d)
local notation "T₂" => (Traced a b η χ u X U T (η^d))
local notation "ε₁" => (η^α)
local notation "hD" => (V₀ η χ u X ≤ M*ε₁*A₂)
local notation "pT" => (Logistic.Timing a.p η q₁ v t₁ C₀)
local notation "U₀" => (Supply a b χ₀ V₀ K D H)
local notation "A₃" => (2+Spin.cond a)
local notation "C₄" => (latePrice A₃ C₂ C₃ a.p v)
local notation "W₀" => (profile a b η χ u Extraction.mixed)
local notation "D₂" => (sensitivity a b η χ u)
local notation "y₁" => (fun h => sc a η χ + η^3*h)
local notation "height₁" => (Logistic.height a b η χ X)
local notation "a₀" => (localUpper a b η χ u X)
local notation "m₀" => (mEta a b η χ u Extraction.mixed)
local notation "q₀" => (qStar a b η χ u Extraction.mixed)
local notation "G₁" => (gap a η X)
local notation "β₁" => (1/10:ℝ)
local notation "Q₁" => (Controlled a η δ (W₀ (height₁ T) X) (u (s₁ T) X))


structure Placement (a : Data) (b : Setup) (η χ : ℝ) : Prop where
  pos : 0 < entry a b η
  start : entry a b η ≤ stamp a η χ (-b.h₀/2)
  stop : stamp a η χ (b.g₀/4) ≤ finish a b η
  cap : finish a b η ≤ a.p+1

lemma placement (ha : a.Valid) (hb : b.Valid a h₁) (hl : ClockExists a) (χ₀) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ χ, |χ| ≤ χ₀ → Placement a b η χ := by
  obtain ⟨B,hB,ht⟩ := hl
  have hp := ha.p_pos
  have hy := div_pos ha.Y_pos hp
  have hg := hb.2.1
  have hh := hb.1
  have hk := zero_lt_one.trans hb.2.2.2.2.2.2.2.1
  have hk' : Tendsto (fun η => b.Kstar*η/a.p) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (eta_tendsto.const_mul b.Kstar).div_const a.p
  filter_upwards [eta_small,ht,drift_zero a χ₀ (lt_min (half_pos hh)
    (show 0 < b.g₀/8 by positivity)),hk'.eventually_le_const (show 0 < b.g₀/8 by positivity),
    (slow_fixed a (-B-b.h₀)).eventually_const_lt hp,
    (slow_fixed a (B+b.g₀/2+a.Y/a.p)).eventually_le_const (lt_add_one _)]
    with η he h₀ hd h₁' h₂ h₃ χ hc
  have hm := (slow_mono (a := a) he.1).monotone
  obtain ⟨ht₁,ht₂⟩ := abs_le.mp h₀.2.2.1
  obtain ⟨h₄,h₅⟩ := le_min_iff.mp (hd _ hc)
  have hη := he.1
  refine ⟨h₂.trans_le (hm (by linarith)),?_,?_,(hm ?_).trans h₃⟩
  · rw [stamp_eq]
    apply hm
    linarith only [(abs_le.mp h₄).1,hy]
  · rw [stamp_eq,finish,sub_div]
    apply hm
    linarith only [(abs_le.mp h₅).2,h₁']
  rw [sub_div]
  linarith only [ht₂,show 0 ≤ b.Kstar*η/a.p by positivity]

lemma Placement.contains (hw : Placement a b η χ) (ha : a.Valid)
    (h₁ : entry a b η ≤ s) (h₂ : s ≤ finish a b η) : s ∈ a.window :=
  ⟨(neg_nonpos.mpr ha.T_pos.le).trans (hw.pos.le.trans h₁),h₂.trans hw.cap⟩

end Peak
end DelayedHopf
