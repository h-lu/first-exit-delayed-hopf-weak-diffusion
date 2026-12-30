module

public import HopfSolutions.Proof.SatLateBound

/-! Application of the post-threshold comparison at the specified reference point. -/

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
local notation "A₃" => (2+Spin.cond a)
local notation "C₄" => (latePrice A₃ C₂ C₃ a.p v)

lemma late_size (g₂ : g₁') (hp : Traced a b η χ u X U T (η^2)) (ht : t ∈ Icc x T) :
    ‖u (s₁ t) X‖ + ‖Spin.center (U t)‖ ≤ 1+2*A₃ := by
  have h := g₂.input
  have he := h.small.1
  have hr := h.mixed.radius
  have hh := hp.at_origin he (g₂.shift ht)
  have hx := norm_le_norm_sub_add (u (s₁ t) X) (V₁ t 0)
  have hy := Patch.draw_bound hr
    (by simpa using hr.le : |(0:ℝ)| ≤ r₁) (g₂.size ht) (N a η) X
  linarith only [hh,hx,hy,Spin.center_le hr (g₂.size ht),pow_le_one₀ he.le h.small.2 (n := 2)]

lemma Linked.late (g₂ : Linked a b η χ u X V₀ K M v α x T 2)
    (hx : X₀) (hd : C₄*ε₁ ≤ δ) (ht : t ∈ Icc x T) :
    Logistic.Accurate a b η χ u X t δ := by
  obtain ⟨S,U,gs,_,gp⟩ := g₂
  have h := gs.input
  have ha := h.valid
  have he := h.small.1
  have hp := ha.plateau_pos he
  have hy : D₁ t = Logistic.weight P₀ (Logistic.curve P₀ (v*Real.exp (a.p*(t-x)))) := by
    dsimp only
    rw [Logistic.model_sq hp,Spin.at_delay gs.cross]
  have hw : Spin.fall a.p (t-x) ≤ weightCost a.p v*D₁ t := by
    rw [hy]
    exact late_weight ha.p_pos (sub_nonneg.mpr ht.1) ⟨(ha.plateau_gt he).le,gs.small.cap⟩ gs.level
  have hw₀ : 0 ≤ D₁ t := by
    rw [hy]
    exact Logistic.weight_nn hp ⟨Logistic.curve_nn hp _,(Logistic.curve_upper hp _).le⟩
  have hu := (gp.saturated he (gs.shift ht) (gs.run.kept t) gs.mean).trans
    (add_le_add le_rfl (gs.modes ht))
  unfold Logistic.Accurate
  rw [model_profile ha he hx]
  refine ⟨window gs (gs.shift ht),?_⟩
  exact (late_bound_sq h.small gs.small.before.exponent ha.p_pos gs.level gs.positive.le
    gs.powerPrice_nn hw₀ hw (late_size gs gp ht) hu (gs.accurate ht)).trans
      (mul_le_mul_of_nonneg_right hd (add_nonneg hw₀ he.le))

end Saturate
end DelayedHopf
