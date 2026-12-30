module

public import HopfSolutions.Proof.PeakControl

/-! Control until the seed reaches its reference level, including a zero seed. -/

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


lemma background (hα : 0 < α) (hd : 0 < δ) (K) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), η^2 + (K*√η + K*η^α) ≤ min 1 (δ/3) := by
  have hh : Tendsto (fun η => η^2+(K*√η + K*η^α)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (eta_tendsto.pow 2).add
      ((Fast.sqrt_zero.const_mul K).add (Logistic.scale_mul hα K))
  exact hh.eventually_le_const (lt_min zero_lt_one (by positivity))

lemma tiny (hi : Input a b η χ u X V₀ K P V) (hc : |χ| ≤ Spin.angle a)
    (hy : T ≤ C*L η) (hu : LocalPDE.Solution a η χ D H u)
    (hp : Patch.Ready a b K (Saturate.bound a K) D H C η 2)
    (hm : Amplify.Scale a K M α η) (hh : Drive a b η χ u X V₀ M α A T)
    (hb : η^2 + (C₁'*√η + C₁'*ε₁) ≤ min 1 (δ/3)) :
    ‖u (s₁ T) X - Z₂ T‖ ≤ min 1 (δ/3) := by
  have he := hi.small.1
  obtain ⟨S,hs,h₀⟩ := hi.launch hm hh (Patch.limit η)
  obtain ⟨U,hv⟩ := h₀.evolution hs.symm hi.real
  have h₁ := hi.advance hm hh h₀ hv
  have h₂ := Saturate.trace hi hc hh.time.2 hy hu hp hs hv
    (fun t ht => (h₁.size _ ht).le (early_bound hi.valid _))
  have ht : T ∈ Icc (0:ℝ) T := ⟨hh.time.1,le_rfl⟩
  have hp' := (hi.constant hm).1
  exact (h₂.amplifying he ht (h₁.distance _ ht)).trans ((add_le_add le_rfl
    (add_le_add le_rfl (mul_le_of_le_one_right (by positivity) hh.stop))).trans hb)

lemma low_control (ha : a.Valid) (he : 0 < η) (hx : X₀)
    (hv : v < √a.p/10) (hw : w₂ T ≤ v)
    (hh : ‖u (s₁ T) X - Z₂ T‖ ≤ min 1 (δ/3)) : Q₁ := by
  have hg : ‖Z₂ T‖ ≤ v := by
    apply (Logistic.model_le (ha.plateau_pos he) ..).trans
    rw [origin_norm he]
    exact hw
  rw [model_profile ha he hx]
  have hp := Real.sq_sqrt ha.p_pos.le
  have hs := Real.sqrt_le_one.mpr ha.p_lt_one.le
  exact small (by linarith) (by nlinarith [norm_nonneg (Z₂ T),ha.p_pos]) hh

end Peak
end DelayedHopf
