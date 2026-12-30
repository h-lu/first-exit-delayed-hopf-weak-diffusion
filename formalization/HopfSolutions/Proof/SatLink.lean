module

public import HopfSolutions.Proof.SatSupply

/-! A single projected trajectory and trace for each prescribed logarithmic horizon. -/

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

def Linked (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (X : Space)
    (V₀ : Variations) (K M v α x T : ℝ) (d : ℕ) :=
  ∃ S U, Spin.Stage a b η χ u X V₀ K M v α x T
      (Fast.selected a b η χ u X) (Fast.solution a b η χ u X) S U ∧
    GrowthPhase a b η χ u X ‖(signal a b η χ u X).1‖ α x K (price₀ a K M) S U ∧
    Traced a b η χ u X U T (η^d)

lemma horizon (C : ℝ) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), C*L η ≤ terminal η := by
  filter_upwards [eta_small,tendsto_L.eventually (eventually_ge_atTop C)] with η he hl
  exact (mul_le_mul_of_nonneg_right hl (zero_le_one.trans he.2.2.1)).trans_eq (sq _).symm

lemma starting (K : ℝ) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), η^(8/3:ℝ)*K ≤ √η := by
  filter_upwards [eta_small,(Logistic.scale_mul (by norm_num : (0:ℝ) < 8/3-1/2) K).eventually_le_const
    zero_lt_one] with η he hk
  rw [Real.sqrt_eq_rpow]
  have hv := mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg he.1.le (1/2))
  rw [mul_assoc,← Real.rpow_add he.1,sub_add_cancel,mul_comm K,one_mul] at hv
  exact hv

lemma drive (he : η ∈ Ioc 0 1) (hα : α ∈ Ioc 0 (1/4))
    (hk : a₁*A₂ ≤ √η) (hm : hD) (hv : v ∈ Ioc 0 1)
    (hx : w₂ x = v) (ht : x ∈ Icc 0 T₀) :
    Drive a b η χ u X V₀ M α A₂ x := by
  have hh : 0 < A₂ := by
    apply lt_of_le_of_ne (norm_nonneg _)
    intro he'
    have : (0:ℝ) = v := by simpa [Logistic.ray,Logistic.seed,← he'] using hx
    exact hv.1.ne this
  have h₁ := he.1
  refine ⟨hh,le_rfl,hm,?_,ht,hx.le.trans hv.2⟩
  apply (pow_le_pow_left₀ (by positivity) hk 2).trans
  rw [Real.sq_sqrt he.1.le]
  exact (Fast.eta_sqrt he).trans (Spin.hierarchy he hα).2.1


theorem Supply.linked (w₀ : U₀) (hs : SignalBounds a b χ₀ j₁)
    (hM : 0 ≤ M) (hα : α ∈ Ioc 0 (1/4)) (hv : v ∈ Ioc 0 1) (C d) :
    Uniform a χ₀ fun η χ u => ∀ X ∈ sublevel a η b.g₀,
      V₀ η χ u X ≤ M*η^α*‖(signal a b η χ u X).1‖ →
      ∀ x T : ℝ, 0 ≤ x → x ≤ T → T ≤ C*L η →
        Logistic.ray a.p (Logistic.seed a b η χ u X) x = v →
        Linked a b η χ u X V₀ K M v α x T d := by
  obtain ⟨_,B,_,_,hh⟩ := hs
  filter_upwards [w₀.uniform,w₀.ready C d,Spin.ready w₀.valid w₀.kp hM hα v,
    starting B,hh,horizon C] with η h₀ h₁ h₂ h₃ h₄ h₅ χ hc u hu X hx hm x T ht ht' hy hw
  obtain ⟨hq,hi⟩ := h₀ _ hc _ hu
  have hg := hi X hx
  have he := hg.small
  have hk := (mul_le_mul_of_nonneg_left ((h₄ _ hc _ hu).1 X hx).1
    (Real.rpow_nonneg he.1.le (8/3))).trans h₃
  have hd := drive he hα hk hm hv hw ⟨ht,ht'.trans (hy.trans h₅)⟩
  have ha := hc.trans w₀.phase
  obtain ⟨S,U,hS,g₂,hg'⟩ := continued hg h₂ ha hv.1 hw hd ht' (hy.trans h₅)
  exact ⟨S,U,g₂,hg',trace hg ha (hy.trans h₅) hy hq h₁ hS g₂.run (fun _ hs => budget g₂ hs)⟩

end Saturate
end DelayedHopf
