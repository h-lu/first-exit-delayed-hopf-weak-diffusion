module

public import HopfSolutions.Proof.PeakScales

/-! The peak window localizes the elapsed time and the arrival gap simultaneously. -/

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


def radius (a : Data) (b : Setup) (K C : ℝ) :=
  K+1/(2*a.p)+|C|+8/(3*a.p)+|b.Kstar/a.p|

lemma radius_bound (a : Data) (he : 0 < η) (hl : 1 ≤ L η)
    (hm : y ≤ K*L η) (b C) :
    edge a η y C + Logistic.offset a b η ≤ radius a b K C*η*L η := by
  have h₁ (c : ℝ) := (le_abs_self c).trans (le_mul_of_one_le_right (abs_nonneg _) hl)
  have h₂ : y+L η/(2*a.p)+C+(8*L η/(3*a.p)+b.Kstar/a.p) ≤ radius a b K C*L η := by
    unfold radius
    rw [show L η/(2*a.p) = (1/(2*a.p))*L η by ring,
      show 8*L η/(3*a.p) = (8/(3*a.p))*L η by ring]
    linarith only [hm,h₁ C,h₁ (b.Kstar/a.p)]
  unfold edge Logistic.offset
  linarith only [mul_le_mul_of_nonneg_left h₂ he.le]

lemma near (ha : a.Valid) (he : 0 < η) (hl : 1 ≤ L η)
    (hm : m₀ ≤ K*L η) (hmin : IsLeast (times a η) (tStar a η))
    (hx : X₀) (ht : 0 ≤ T) (hw : height₁ T ≤ edge a η m₀ C) :
    X ∈ sublevel a η (radius a b K C*η*L η) ∧ T ≤ radius a b K C*L η := by
  have hx' := ((Clock.sublevel_iff ..).mp hx).1
  have hg := Clock.gap_nonneg hmin hx'
  have hu := radius_bound a he hl hm b C
  rw [Logistic.height_eq ha he] at hw
  refine ⟨(Clock.sublevel_iff ..).mpr ⟨hx',by linarith only [hu,hw,mul_nonneg he.le ht]⟩,
    le_of_mul_le_mul_left ?_ he⟩
  linarith only [hu,hw,hg]

end Peak
end DelayedHopf
