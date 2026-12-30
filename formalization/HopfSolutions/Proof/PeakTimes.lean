module

public import HopfSolutions.Proof.PeakPost
public import HopfSolutions.Proof.RangeEntrance
public import HopfSolutions.Proof.Margins

/-! Comparison of slow and carrier time and uniform bounds on the shift of the window. -/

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


def entry (a : Data) (b : Setup) (η : ℝ) := slow a η (tStar a η-b.h₀)
def finish (a : Data) (b : Setup) (η : ℝ) :=
  slow a η (tStar a η + b.g₀/2 + (a.Y-b.Kstar*η)/a.p)
def drift (a : Data) (η χ : ℝ) := η*(8/(3*a.p)-gammaShift a χ)*L η
def stamp (a : Data) (η χ h : ℝ) := sc a η χ + η^3*h

lemma stamp_eq (a η χ h) :
    stamp a η χ h = slow a η (tStar a η+a.Y/a.p+drift a η χ+h) := by
  simp only [stamp,sc,sa,eps,drift,slow]
  ring

lemma stamp_order (he : 0 < η) (a χ) : StrictMono (stamp a η χ) :=
  fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left h (pow_pos he 3)) _

lemma drift_zero (a : Data) (χ₀ : ℝ) (hε : 0 < ε) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ χ : ℝ, |χ| ≤ χ₀ → |drift a η χ| ≤ ε := by
  obtain ⟨K,hk,h⟩ := Passage.shift_bound a χ₀
  have ht : Tendsto (fun η => (|8/(3*a.p)|+K)*(η*L η)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using tendsto_eta_L.const_mul (|8/(3*a.p)|+K)
  filter_upwards [eta_small,ht.eventually_le_const hε] with η he hh χ hc
  have h₁ := he.1
  have h₂ := zero_le_one.trans he.2.2.1
  rw [drift,abs_mul,abs_mul,abs_of_pos h₁,abs_of_nonneg h₂,mul_comm η,mul_assoc]
  exact (mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add le_rfl (h _ hc)))
    (by positivity)).trans hh

lemma slow_fixed (a : Data) (t) :
    Tendsto (fun η => slow a η t) (𝓝[>] (0:ℝ)) (𝓝 a.p) := by
  simpa [slow] using (tendsto_s₀ a).add ((eta_tendsto.pow 3).mul_const t)

end Peak
end DelayedHopf
