module

public import HopfSolutions.Proof.SatRead
public import HopfSolutions.Proof.AmpSupply
public import HopfSolutions.Proof.LogisticPoint

/-! Uniform inputs for local comparisons of the physical and projected evolutions. -/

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

structure Supply (a : Data) (b : Setup) (χ₀ : ℝ) (V₀ : Variations) (K D H : ℝ) : Prop where
  valid : a.Valid
  phase : χ₀ ≤ Spin.angle a
  radius : 0 < b.Rstar
  large : 1 ≤ K
  cap : bound a K ≤ D
  uniform : Uniform a χ₀ fun η χ u =>
    LocalPDE.Solution a η χ D H u ∧ ∀ X ∈ sublevel a η b.g₀,
      Input a b η χ u X V₀ K (Fast.selected a b η χ u X) (Fast.solution a b η χ u X)

theorem supply (p : Transfer.Basis a b χ₀ B) (hc : δ ≤ χ₀) (hd : δ ≤ Spin.angle a)
    (hv : VariationLaw a b δ V₀) :
    ∃ K D H, Supply a b δ V₀ K D H := by
  obtain ⟨K,hK,hk⟩ := Amplify.inputs p hc hv
  obtain ⟨J,H,_,_,hs⟩ := LocalPDE.solutions p.valid δ
  refine ⟨K,max J (bound a K),H,p.valid,hd,zero_lt_one.trans p.setup.2.2.2.2.2.1,
    hK,le_max_right ..,?_⟩
  filter_upwards [hk,hs] with η h₁ h₂ χ hχ u hu
  exact ⟨Patch.enlarge (h₂ χ hχ u hu) (le_max_left ..),h₁ χ hχ u hu⟩

lemma Supply.kp (w₀ : Supply a b χ₀ V₀ K D H) : 0 < K := zero_lt_one.trans_le w₀.large

lemma Supply.ready (w₀ : Supply a b χ₀ V₀ K D H) (C : ℝ) (d : ℕ) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), Patch.Ready a b K (bound a K) D H C η d :=
  Patch.ready w₀.valid w₀.radius w₀.kp.le (bound_pos w₀.valid w₀.kp.le).le w₀.cap ..

lemma trace (hi : Input a b η χ u X V₀ K P V) (hc : |χ| ≤ Spin.angle a)
    (ht : T ≤ T₀) (hy : T ≤ C*L η) (hu : LocalPDE.Solution a η χ D H u)
    (hp : J₂) (hs : CoversRange S (Patch.limit η))
    (g₂ : Run a b η χ X S m₁ P T U)
    (hb : ∀ t ∈ Icc 0 T, Budget m₁ r₁ (bound a K) (U t)) : T₂ :=
  fun _ ht' _ hz => hp.reconstruct hi (Spin.angle_one hc) g₂ hs hb hu ht hy ht' hz

end Saturate
end DelayedHopf
