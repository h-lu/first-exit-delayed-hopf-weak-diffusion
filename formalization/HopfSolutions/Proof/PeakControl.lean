module

public import HopfSolutions.Proof.SatWindow

/-! Absolute comparison at small intensity and a relative bound at intensities near the plateau. -/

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
local notation "J₂" => (Patch.Ready a b K (bound a K) D H C η d)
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

def Controlled (a : Data) (η δ w : ℝ) (ξ : ℂ) :=
  |‖ξ‖^2-w| ≤ δ ∧
    (a.p/2 ≤ w → |‖ξ‖^2-w| ≤ δ*(Logistic.weight (plateau a η) w + η))

lemma low (hw : w < a.p/2) (hh : |‖ξ‖^2-w| ≤ δ) :
    Controlled a η δ w ξ := ⟨hh,fun ht => False.elim (hw.not_ge ht)⟩

lemma saturated (he : η ∈ Ioc 0 1) (hp : 0 < P₀) (hu : P₀ ≤ 2)
    (hw : w ∈ Icc (0:ℝ) P₀) (hd : 0 < δ)
    (hh : |‖ξ‖^2-w| ≤ δ/3*(Logistic.weight P₀ w+η)) :
    Controlled a η δ w ξ := by
  have hb := (Logistic.weight_le hp hw.1).trans (hw.2.trans hu)
  have hs := add_nonneg (Logistic.weight_nn hp hw) he.1.le
  have hd₁ := mul_le_mul_of_nonneg_left (show Logistic.weight P₀ w+η ≤ 3 by linarith [he.2]) hd.le
  exact ⟨hh.trans (by linarith only [hd₁]),
    fun _ => hh.trans (mul_le_mul_of_nonneg_right (by linarith) hs)⟩

lemma small (hz : ‖ζ‖ ≤ 1) (hw : ‖ζ‖^2 < a.p/2)
    (hx : ‖ξ-ζ‖ ≤ min 1 (δ/3)) :
    Controlled a η δ (‖ζ‖^2) ξ := by
  apply low hw
  apply (Saturate.power_diff ..).trans
  have h₁ := (le_min_iff.mp hx).1
  have h₂ := (le_min_iff.mp hx).2
  linarith only [mul_le_mul_of_nonneg_right
    (show ‖ξ‖+‖ζ‖ ≤ 3 by linarith only [norm_le_norm_sub_add ξ ζ,h₁,hz])
    (norm_nonneg (ξ-ζ)),h₂]

end Peak
end DelayedHopf
