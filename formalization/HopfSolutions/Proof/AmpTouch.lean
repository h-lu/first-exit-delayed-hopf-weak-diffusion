module

public import HopfSolutions.Proof.AmpInput
public import HopfSolutions.Proof.OscValue

/-! Keeping the physical vertex error at the exact projected Cauchy datum. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Amplify

open Tracks Spectral Passage Growth
variable {a : Data} {b : Setup} {η χ χ₀ c h k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X : Space} {u : Trajectory} {i : Channel} {j n : ℤ} {d m : ℕ} {S : Finset ℤ}
variable {P Q J W : Jet} {U V : ℝ → Jet} {I : Set ℝ} {f g : ℕ → ℂ}

open Fast Band
variable {T₁ ε δ H L₀ A₀ B₀ K₀ : ℝ} {ζ : ℂ} {F : Fast.System}
variable {Y Z : ℝ → Jet} {q : ℝ → ℂ}

open Emission Completion
variable {h₀ g₀ : ℝ} {d₀ : UniformData a χ₀ h₀ g₀} {V₀ : Variations}
local notation "m₁" => (smallDegree η)
local notation "r₁" => (Fast.width η)
local notation "T₀" => (Fast.terminal η)
local notation "F₀" => (actual a b η χ X)
local notation "P₁" => (Fast.selected a b η χ u X)
local notation "S₁" => (Fast.solution a b η χ u X)
local notation "s₁" => (fromVertex a b η χ X)
local notation "s₂" => (Fast.tip a b η χ X)
local notation "P₀" => (plateau a η)
local notation "a₁" => (η^(8/3:ℝ))
local notation "ζ₁" => (((η^(8/3:ℝ):ℝ):ℂ) * Prod.fst (signal a b η χ u X))
local notation "V₂" => (V₀ η χ u X)
local notation "X₀" => (X ∈ sublevel a η b.g₀)
local notation "C₀" => (growthCost K)
local notation "x₀" => (a₁ * A)
local notation "A₁" => (K*Real.sqrt η)
local notation "s₀'" => (s₁ 0)

lemma touch (e : Analysis d₀ b B η χ X u) (hx : X₀)
    (hK : physicalCost d₀.ρ d₀.K ≤ K) (h : Agreement a b η χ X u e.U) :
    Touch a b η χ u X P₁ K := by
  have ht := contains e hx
  have hg := e.run.data.room
  have hr := rad_lower _ hg.Rpos hg.ep hg.spare ht.2
  have ho := mul_pos hg.Rpos hg.ep
  have ha := budget_of (ho.le.trans hr) (e.run.on_axis hK ht)
  have hp := narrow_control le_rfl ⟨ho.le,hr⟩ ha.bound
  rw [selected_eq e hx]
  refine ⟨e.U s₂,⟨ha.cut,hp⟩,rfl,?_⟩
  rw [fromVertex,mul_zero,add_zero]
  exact h _ ht

lemma read (he : 0 < η) (h : signal a b η χ u X = Fast.pair a η X P V) :
    P .direct 0 0 - V 0 .direct 0 0 = origin a b η χ u X := by
  have hp := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos he (8/3:ℝ)).ne'
  rw [origin,h,Fast.pair]
  exact (mul_div_cancel₀ _ hp).symm

lemma variation_read (e : Analysis d₀ b B η χ X u) (hx : X₀)
    (hm : Mixed a b η χ X P₁ b.ball S₁)
    (h : DelayedHopf.Oscillation.Agrees a b η χ u V₀)
    (hg : 0 < b.g₀) : variation η P₁ S₁ = V₂ := by
  have hx' := Clock.sublevel_mono a η (by linarith : b.g₀ ≤ 3*b.g₀/2) hx
  have hv := h _ hx' _ _ (e.transport hx)
  change ∀ S, Mixed a b η χ X (Fast.projection a b η χ X e.U) b.ball S →
    V₂ = variation η (Fast.projection a b η χ X e.U) S at hv
  rw [← selected_eq e hx] at hv
  exact (hv _ hm).symm

end Amplify
end DelayedHopf
