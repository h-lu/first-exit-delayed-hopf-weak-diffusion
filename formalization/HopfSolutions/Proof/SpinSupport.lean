module

public import HopfSolutions.Proof.SpinEvolution
public import HopfSolutions.Proof.BandBudget

/-! Support functions for the rotating norm on arbitrary subintervals and frequency subsets. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Spin

open Tracks Spectral Passage Growth
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X : Space} {u : Trajectory} {i : Channel} {j n : ℤ} {d m : ℕ} {S : Finset ℤ}
variable {P Q J W : Jet} {U V : ℝ → Jet} {I : Set ℝ} {f g : ℕ → ℂ}

open Fast Band
variable {T₁ ε δ H L₀ A₀ B₀ K₀ : ℝ} {ζ : ℂ} {F : Fast.System}
variable {Y Z : ℝ → Jet} {q : ℝ → ℂ}
variable {α β₀ γ e d₀ d₁ v₀ : ℝ} {ξ ζ₀ z₀ z₁ c₀ c₁ : ℂ}
variable {V₀ : Variations} {I₀ : Set ℝ} {S₀ : Finset ℤ}

local notation "F₀" => (actual a b η χ X)
local notation "P₀" => (plateau a η)
local notation "s₁" => (fromVertex a b η χ X)
local notation "Z₀" => (Logistic.model a.p P₀ χ ζ)
local notation "q₀" => (Logistic.turn a.p P₀ χ ζ)
local notation "E₀" => (fun s => U s - single (Z₀ s))
local notation "w₀" => (fun s => ‖Z₀ s‖^2)
local notation "e₀" => (fun s => Logistic.defect a.p P₀ (s₁ s) (w₀ s))
local notation "G₀" => (fun s => single ((e₀ s:ℂ)*Z₀ s))
local notation "J₀" => (fun s => Fast.System.react F₀ (excess (U s) (single (Z₀ s)) (single (Z₀ s))) + Fast.System.feed F₀ + G₀ s)
local notation "Y₀" => (state a η χ ζ U)

lemma support (ha : a.Valid) (he : 0 < η) (hc : |χ| ≤ 1)
    (h : Conditions F₀ m r T₁ K c M D) (g₀ : Run a b η χ X S m P T U)
    (hi : I ⊆ Icc 0 T) (ht : t ∈ I) (ht' : t ∈ Icc 0 T₁) (hs : S₀ ⊆ S)
    (hd : ∀ n ∈ S₀, decay a n + surcharge a η χ (w₀ t) c n ≤ A) :
    Support (fun s => total S₀ m r (Y₀ s)) I t
      (A*total S₀ m r (Y₀ t) + 4*total S₀ m r (J₀ t)) := by
  have hξ := Logistic.turn_norm a.p P₀ χ ζ t
  have hr := h.radius.le
  have hv := evolution (ζ := ζ) ha he g₀ (hi ht)
  have h₁ : Forced S₀ m I t Y₀ (eigen a)
      (forcing a η χ (w₀ t) (q₀ t) (E₀ t) ((F₀).lin t (E₀ t)) (J₀ t)) :=
    fun i n hn d hd' => (hv i n (hs hn) d hd').mono hi
  have hb := (budget hr (g₀.kept t)).sub hr (single_budget m r (Z₀ t))
  have h₂ (n) (hn : n ∈ S₀) :
      decay a n * jetMass m r (Y₀ t) n +
        jetMass m r (forcing a η χ (w₀ t) (q₀ t) (E₀ t) ((F₀).lin t (E₀ t)) (J₀ t)) n ≤
      A * jetMass m r (Y₀ t) n + jetMass m r (transform a χ (q₀ t) (J₀ t)) n := by
    apply (add_le_add le_rfl (forcing_mass ha hc h ht' hb.cut hξ η (w₀ t) (J₀ t) n)).trans
    rw [← add_assoc, state, ← add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (hd _ hn) (jet_nonneg hr ..)) le_rfl
  exact (Band.support h.radius ht h₁ (fun i n _ => decay_eigen ha i n) h₂).le
    (add_le_add le_rfl (total_upper ha hc hr hξ S₀ m (J₀ t)))

end Spin
end DelayedHopf
