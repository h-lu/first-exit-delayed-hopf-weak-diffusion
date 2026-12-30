module

public import HopfSolutions.Proof.PeakPlacement

/-! Uniform placement of the last time for a fixed peak window. -/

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


lemma edge_small (hh : 0 < h₀) (hg : 0 < g₀) (a : Data) (K C) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ y ∈ Icc (-K) (K*L η),
      edge a η y C ∈ Icc (-h₀/2) (g₀/4) := by
  have h₁ : Tendsto (fun η => η*(-K) + η*L η/(2*a.p) + η*C)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((eta_tendsto.mul_const (-K)).add
      (tendsto_eta_L.div_const (2*a.p))).add (eta_tendsto.mul_const C)
  have h₂ : Tendsto (fun η => K*(η*L η) + η*L η/(2*a.p) + η*C)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((tendsto_eta_L.const_mul K).add
      (tendsto_eta_L.div_const (2*a.p))).add (eta_tendsto.mul_const C)
  filter_upwards [eta_small,h₁.eventually_const_le (by linarith : -h₀/2 < 0),
    h₂.eventually_le_const (by positivity : 0 < g₀/4)] with η he hl hu y hy
  rw [edge,mul_add,mul_add,← mul_div_assoc]
  exact ⟨hl.trans (by linarith only [mul_le_mul_of_nonneg_left hy.1 he.1.le]),
    le_trans (by linarith only [mul_le_mul_of_nonneg_left hy.2 he.1.le]) hu⟩

lemma last_range (ha : a.Valid) (hb : b.Valid a h₁) (hl : ClockExists a)
    (hs : SignalBounds a b χ₀ d) (C) :
    Uniform a χ₀ fun η χ u => 0 < last a b η χ u C ∧
      last a b η χ u C ∈ a.window ∧ last a b η χ u C ≤ finish a b η := by
  obtain ⟨_,K,_,_,h₀⟩ := hs
  filter_upwards [placement ha hb hl χ₀,h₀,edge_small hb.1 hb.2.1 a K C,eta_small] with
    η h₂ h₃ h₄ he χ hc u hu
  obtain ⟨_,_,_,_,h₅,h₆,_⟩ := h₃ _ hc _ hu
  have h₇ := h₄ _ ⟨h₅,h₆⟩
  have hw := h₂ _ hc
  have hm := (stamp_order he.1 a χ).monotone
  have h₈ := hw.start.trans (hm h₇.1)
  have h₉ := (hm h₇.2).trans hw.stop
  rw [edge_eq]
  exact ⟨hw.pos.trans_le h₈,hw.contains ha h₈ h₉,h₉⟩

end Peak
end DelayedHopf
