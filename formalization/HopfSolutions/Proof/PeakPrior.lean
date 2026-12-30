module

public import HopfSolutions.Proof.PeakHistory

/-! Physical comparison on the portion preceding each local vertex. -/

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


lemma past_profile (ha : a.Valid) (he : 0 < η)
    (hq : ∀ X ∈ sublevel a η b.g₀, ‖(signal a b η χ u X).1‖ ≤ B)
    (ht : Past a b η χ X (stamp a η χ h)) :
    W₀ h X ≤ B^2*η^(16/3:ℝ) := by
  by_cases hx : X₀
  · exact Logistic.early ha he hx (hq X hx) (ht hx)
  rw [Logistic.outside hx]
  positivity

lemma initial_small (ha : a.Valid) (K B : ℝ) (hd : 0 < δ) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), K^2*η + B^2*η^(16/3:ℝ) ≤ δ ∧ B^2*η^(16/3:ℝ) < a.p/2 := by
  have h := Logistic.scale_mul (by norm_num : (0:ℝ) < 16/3) (B^2)
  have h₁ : Tendsto (fun η : ℝ => K^2*η+B^2*η^(16/3:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (eta_tendsto.const_mul (K^2)).add h
  exact (h₁.eventually_le_const hd).and (h.eventually_lt_const (half_pos ha.p_pos))

lemma prior (ha : a.Valid) (hh : History a b χ₀) (hs : SignalBounds a b χ₀ d)
    (hd : 0 < δ) :
    Uniform a χ₀ fun η χ u => ∀ h : ℝ, stamp a η χ h ∈ Icc (-a.T) (finish a b η) →
      ∀ X, Past a b η χ X (stamp a η χ h) →
        Controlled a η δ (profile a b η χ u .mixed h X) (u (stamp a η χ h) X) := by
  obtain ⟨K,hK,h⟩ := hh
  obtain ⟨_,B,_,_,hh'⟩ := hs
  filter_upwards [h,hh',initial_small ha K B hd,eta_small] with η h₀ h₁ h₂ he χ hχ u hu l ht X hx
  have hl := h₀ _ hχ _ hu _ ht X hx
  have hm := past_profile ha he.1 (fun _ h => ((h₁ _ hχ _ hu).1 _ h).1) hx
  apply low (hm.trans_lt h₂.2)
  have hv := (pow_le_pow_left₀ (norm_nonneg _) hl 2)
  rw [mul_pow,Real.sq_sqrt he.1.le] at hv
  have hp := (Logistic.mem (ha.plateau_pos he.1) b χ u .mixed l X).1
  exact (abs_sub ..).trans (by
    rw [abs_of_nonneg (sq_nonneg _),abs_of_nonneg hp]
    exact (add_le_add hv hm).trans h₂.1)

end Peak
end DelayedHopf
