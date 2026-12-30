module

public import HopfSolutions.Proof.PeakGeometry

/-! Comparison on all near-minimum points after their vertex through the final peak window. -/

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


def Post (a : Data) (b : Setup) (χ₀ : ℝ) :=
  ∀ C δ : ℝ, 0 < δ → Uniform a χ₀ fun η χ u =>
    ∀ X ∈ sublevel a η b.g₀, ∀ h : ℝ, h ≤ edge a η (mEta a b η χ u .mixed) C →
      fromVertex a b η χ X 0 ≤ sc a η χ + η^3*h →
      Controlled a η δ (profile a b η χ u .mixed h X) (u (sc a η χ + η^3*h) X)

theorem post (w₀ : U₀) (hL : ClockExists a) (hs : SignalBounds a b χ₀ j₁)
    (hw : TwoScales a b χ₀ j₁ C₆ V₀) (hv : 0 < v) (hu : v < √a.p/10) :
    Post a b χ₀ := by
  intro C δ hd
  have ha := w₀.valid
  obtain ⟨_,_,hl⟩ := hL
  obtain ⟨k,B,hk,_,hb⟩ := id hs
  obtain ⟨A,hA,hh⟩ := hw.1 (radius a b B C)
  have hα : β₁ ∈ Ioc (0:ℝ) (1/4) := by constructor <;> norm_num
  have hg := test w₀ hs hA.le hα hv hu hd (radius a b B C)
  filter_upwards [hl,hb,hh,hg,eta_small,tiny_scale,ray_small (Real.exp (a.p*C)) hv]
    with η h₁ h₂ h₃ h₄ he h₅ h₆ χ hc u hm X hx h hy ht
  let T := Transfer.elapsed a b η χ h X
  have ht' : 0 ≤ T := (Patch.slope he.1 a b χ X).le_iff_le.mp (by
    simpa only [T,Logistic.at_elapsed he.1] using ht)
  have h₀ := Logistic.height_elapsed he.1 a b χ X h
  obtain ⟨_,_,hQ,_,_,hM,_⟩ := h₂ _ hc _ hm
  have hq := (mul_pos hk (Real.rpow_pos_of_pos he.1 _)).trans_le hQ
  have hy' := h₀.le.trans hy
  obtain ⟨hx',ht''⟩ := near ha he.1 he.2.2.1 hM h₁.2.1 hx ht' hy'
  have hi := suitable ha ⟨he.1,he.2.1⟩ hq hA.le ht' hy' (h₃ _ hc _ hm X hx').2 h₅ h₆
  simpa only [T,h₀,Logistic.at_elapsed he.1] using h₄ _ hc _ hm X hx T ⟨ht',ht''⟩ hi

end Peak
end DelayedHopf
