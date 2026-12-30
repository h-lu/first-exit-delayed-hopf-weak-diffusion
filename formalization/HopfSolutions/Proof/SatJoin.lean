module

public import HopfSolutions.Proof.PatchReconstruct
public import HopfSolutions.Proof.AmpLaunch

/-! Joining finite-dimensional continuation and rotating estimates at a common reference level. -/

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

def bound (a : Data) (K : ℝ) := 3+K+Spin.cond a

lemma early_bound (ha : a.Valid) (K) : 3+K ≤ bound a K :=
  le_add_of_nonneg_right (Spin.cond_pos ha).le

lemma late_bound (hk : 0 ≤ K) (a) : 2+Spin.cond a ≤ bound a K :=
  add_le_add (by linarith) le_rfl

lemma bound_pos (ha : a.Valid) (hk : 0 ≤ K) : 0 < bound a K :=
  lt_of_lt_of_le (by positivity) (early_bound ha K)

lemma budget (g₁ : g₁') (ht : t ∈ Icc 0 T) :
    Budget m₁ r₁ (bound a K) (U t) := by
  rcases le_total t x with ht'|ht'
  · obtain ⟨_,hh,_⟩ := g₁.early
    exact (hh.size t ⟨ht.1,ht'⟩).le (early_bound g₁.input.valid K)
  exact (g₁.size ⟨ht',ht.2⟩).le (late_bound g₁.input.kp.le a)

lemma cross (he : 0 < η) (hh : Logistic.ray a.p q₁ x = v) :
    Logistic.ray a.p ‖Z₁‖ x = v := by
  rw [origin_norm he]
  exact hh

lemma join (h : Input a b η χ u X V₀ K P V)
    (hr : Spin.Ready a K M v α η) (hc : |χ| ≤ Spin.angle a)
    (hv : 0 < v) (hx : w₂ x = v) (hh : Drive a b η χ u X V₀ M α A x)
    (hs : 0 ∈ S) (h₀ : J₁) (ht : x ≤ T) (hu : T ≤ T₀)
    (g₂ : Run a b η χ X S m₁ P T U) : g₁' := by
  have hi : x ∈ Icc 0 T := ⟨hh.time.1,ht⟩
  exact ⟨h,hr,hc,hv,cross h.small.1 hx,hi,hu,hs,g₂,
    A,h.advance hr.before hh h₀ (g₂.restrict hi),hh.stop⟩


theorem continued (h : Input a b η χ u X V₀ K P V)
    (hr : Spin.Ready a K M v α η) (hc : |χ| ≤ Spin.angle a)
    (hv : 0 < v) (hx : w₂ x = v) (hh : Drive a b η χ u X V₀ M α A x)
    (ht : x ≤ T) (hu : T ≤ T₀) :
    ∃ S U, CoversRange S (Patch.limit η) ∧
      Spin.Stage a b η χ u X V₀ K M v α x T P V S U ∧
      GrowthPhase a b η χ u X A α x K C₁' S U := by
  obtain ⟨S,hs,h₀⟩ := h.launch hr.before hh (Patch.limit η)
  have hp := hh.time.1.trans ht
  have hb (s) (ht' : s ∈ Icc (0:ℝ) T) (U) (g₂ : Run a b η χ X S m₁ P s U) :
      Budget m₁ r₁ (bound a K) (U s) := by
    rcases le_total s x with ht''|ht''
    · exact (h₀.bounded ht'' g₂ ⟨ht'.1,le_rfl⟩).le (early_bound h.valid _)
    exact budget (join h hr hc hv hx hh hs.zero h₀ ht'' (ht'.2.trans hu) g₂) ⟨ht'.1,le_rfl⟩
  obtain ⟨U,g₂⟩ := exists_run hs.symm hp h.real h.mixed.radius (bound_pos h.valid h.kp.le).le
    (fun s ht' U g₂ n _ => (Shift.mass h.mixed.radius.le (hb s ht' U g₂)).mode _ _)
  exact ⟨S,U,hs,join h hr hc hv hx hh hs.zero h₀ ht hu g₂,
    h.advance hr.before hh h₀ (g₂.restrict ⟨hh.time.1,ht⟩)⟩

end Saturate
end DelayedHopf
