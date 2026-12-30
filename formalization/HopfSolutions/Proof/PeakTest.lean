module

public import HopfSolutions.Proof.PeakAfter

/-! Uniform comparison at every suitable point in a logarithmic interval. -/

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


theorem test (w₀ : U₀) (hs : SignalBounds a b χ₀ j₁)
    (hM : 0 ≤ M) (hα : α ∈ Ioc 0 (1/4)) (hv : 0 < v) (hu : v < √a.p/10)
    (hd : 0 < δ) (C) :
    Uniform a χ₀ fun η χ u => ∀ X ∈ sublevel a η b.g₀,
      ∀ T ∈ Icc (0:ℝ) (C*L η), Suitable a b η χ u X V₀ M v α T →
        Controlled a η δ (profile a b η χ u .mixed (Logistic.height a b η χ X T) X)
          (u (fromVertex a b η χ X T) X) := by
  have ha := w₀.valid
  have hv' := (level ha hv hu).1
  have htime := w₀.linked hs hM hα hv' C 2
  obtain ⟨_,B,_,_,hh⟩ := hs
  filter_upwards [w₀.uniform,w₀.ready C 2,Amplify.scale a w₀.kp hM hα,
    starting B,hh,horizon C,htime,Fast.sqrt_zero.eventually_le_const hv,
    background hα.1 hd C₁',
    (Logistic.scale_mul hα.1 C₄).eventually_le_const (by positivity : 0 < δ/3)]
    with η h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ χ hc u hm X hx T ht hq
  obtain ⟨hf,hg⟩ := h₀ _ hc _ hm
  have hi := hg X hx
  have he := hi.small
  have hk := (mul_le_mul_of_nonneg_left ((h₄ _ hc _ hm).1 X hx).1
    (Real.rpow_nonneg he.1.le (8/3))).trans h₃
  by_cases hw : Logistic.ray a.p (Logistic.seed a b η χ u X) T ≤ v
  · obtain ⟨A,hA⟩ := usable_drive he hα hk hv'.2 ⟨ht.1,ht.2.trans h₅⟩ hq hw
    exact low_control ha he.1 hx hu hw (tiny hi (hc.trans w₀.phase) ht.2 hf h₁ h₂ hA h₈)
  obtain ⟨x,hx',hg'⟩ := reaches ht.1 (hk.trans h₇) (lt_of_not_ge hw).le
  have hg₁ := h₆ _ hc _ hm X hx (suitable_high he.1 hq (lt_of_not_ge hw))
    x T hx'.1 hx'.2 ht.2 hg'
  exact after hg₁ hx hx'.2 hd h₉

end Peak
end DelayedHopf
