module

public import HopfSolutions.Proof.SatEarlyBound

/-! The first comparison for every elapsed time through the threshold. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Saturate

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
variable {j₁ j₂ : ℕ}
local notation "hD" => (V₀ η χ u X ≤ M*ε₁*A₂)
local notation "pT" => (Logistic.Timing a.p η q₁ v t₁ C₀)
local notation "U₀" => (Supply a b χ₀ V₀ K D H)

lemma window (g₂ : g₁') (ht : t ∈ Icc 0 T) : s₁ t ∈ a.window := by
  have h := g₂.input
  have he := h.small.1
  apply (h.clock _ ⟨ht.1,?_⟩).1
  rw [le_div_iff₀ he,mul_comm]
  exact (mul_le_mul_of_nonneg_left (ht.2.trans g₂.stop) he.le).trans
    (g₂.small.before.time.trans one_le_two)

lemma model_ray (ha : a.Valid) (he : 0 < η) (t) : ‖Z₂ t‖^2 = Logistic.curve P₀ (w₂ t) := by
  rw [Logistic.model_sq (ha.plateau_pos he),origin_norm he]
  rfl

lemma model_profile (ha : a.Valid) (he : 0 < η) (hx : X₀) (χ u t) :
    profile a b η χ u .mixed (Logistic.height a b η χ X t) X =
      ‖Logistic.model a.p (plateau a η) χ (origin a b η χ u X) t‖^2 := by
  rw [Logistic.along ha he hx,model_ray ha he]
  rfl

lemma Linked.early (g₂ : Linked a b η χ u X V₀ K M v α x T 2)
    (hx : X₀) (hv : v^2 ≤ a.p) (hd : 0 < δ)
    (h₁ : C₁'*ε₁ ≤ 1) (h₂ : 3*(C₁'*ε₁) ≤ δ/8)
    (ht : t ∈ Icc 0 x) :
    Logistic.Early a b η χ u X t δ (allowance (1+C₁') δ) := by
  obtain ⟨S,U,gs,gh,gp⟩ := g₂
  have h := gs.input
  have ha := h.valid
  have he := h.small.1
  have hp := ha.plateau_pos he
  have hk := gs.price
  have ht' : t ∈ Icc 0 T := ⟨ht.1,ht.2.trans gs.start.2⟩
  have hw : ‖Z₂ t‖ ≤ w₂ t := by
    rw [← show ‖Z₁‖ = q₁ by rw [origin_norm he]; rfl]
    exact Logistic.model_le hp ..
  have hs := gp.amplifying he ht' (gh.distance t ht)
  have hh : η^2 ≤ √η := (show η^2 ≤ η by nlinarith [h.small.2]).trans
    (Fast.eta_sqrt h.small)
  have h₃ : (w₂ t)^2 ≤ P₀ := by
    have h₄ : w₂ t ≤ v := by
      rw [← gs.cross,origin_norm he]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ht.2 ha.p_pos.le)) (by unfold Logistic.seed; positivity)
    exact (pow_le_pow_left₀ ((norm_nonneg _).trans hw) h₄ 2).trans
      (hv.trans (ha.plateau_gt he).le)
  unfold Logistic.Early
  rw [model_profile ha he hx]
  refine ⟨window gs ht',early_bound_sq he (by positivity) hd h₁ h₂ hw ?_ ?_⟩
  · change ‖u (s₁ t) X-Z₂ t‖ ≤ η^2 + (C₁'*√η + C₁'*ε₁*w₂ t) at hs
    linarith only [hs,hh]
  rw [model_ray ha he]
  exact Logistic.weight_small hp h₃

end Saturate
end DelayedHopf
