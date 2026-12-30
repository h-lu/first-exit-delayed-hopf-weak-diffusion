module

public import HopfSolutions.Proof.PeakTest

/-! The maximal linear envelope at the last observation time of a peak window. -/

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


def edge (a : Data) (η y C : ℝ) := η*(y+L η/(2*a.p)+C)

def last (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (C : ℝ) :=
  sc a η χ + eps η*(mEta a b η χ u .mixed + L η/(2*a.p)+C)

lemma edge_eq (a b η χ u C) :
    last a b η χ u C = sc a η χ + η^3*edge a η (mEta a b η χ u .mixed) C := by
  rw [last,eps,edge]
  ring

lemma upper_growth (ha : a.Valid) (he : 0 < η) (h) :
    Logistic.ray a.p (a₁*a₀) (Transfer.elapsed a b η χ h X) =
      q₀ * Real.exp (a.p*(h/η)) := by
  rw [Logistic.ray,mul_right_comm,Transfer.exponential ha he,localUpper,
    ← mul_assoc,← Real.exp_add,← Real.exp_add]
  ring_nf

lemma end_eq (ha : a.Valid) (he : 0 < η) (hq : 0 < q₀) (C) :
    η^(5/8:ℝ) * (q₀ * Real.exp (a.p*(edge a η m₀ C/η))) =
      Real.exp (a.p*C)*η^(1/8:ℝ) := by
  have hp := ha.p_pos
  rw [edge,mul_div_cancel_left₀ _ he.ne',← Logistic.qexp ha hq,← Real.exp_add,
    Real.rpow_def_of_pos he,Real.rpow_def_of_pos he,← Real.exp_add,← Real.exp_add,L_eq]
  congr 1
  field_simp
  ring

lemma little_ray (ha : a.Valid) (he : 0 < η) (hq : 0 < q₀)
    (ht : height₁ T ≤ edge a η m₀ C) :
    Logistic.ray a.p (a₁*(η^(5/8:ℝ)*a₀)) T ≤ Real.exp (a.p*C)*η^(1/8:ℝ) := by
  have hh := upper_growth (a := a) (b := b) (X := X) (χ := χ) (u := u) ha he (height₁ T)
  rw [Logistic.elapsed_height he] at hh
  rw [← end_eq ha he hq C,mul_left_comm a₁,Logistic.ray,mul_assoc,← Logistic.ray,hh]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht he.le) ha.p_pos.le)) hq.le)
      (by positivity)

end Peak
end DelayedHopf
