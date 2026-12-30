module

public import HopfSolutions.Proof.SpinLinear
public import HopfSolutions.Proof.BandCubic

/-! The rotated error and its complete inhomogeneous evolution on a finite band. -/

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

def state (a : Data) (η χ : ℝ) (ζ : ℂ) (U : ℝ → Jet) (t : ℝ) :=
  transform a χ (Logistic.turn a.p (plateau a η) χ ζ t)
    (U t - single (Logistic.model a.p (plateau a η) χ ζ t))

lemma evolution (ha : a.Valid) (he : 0 < η) (g₀ : Run a b η χ X S m P T U)
    (ht : t ∈ Icc 0 T) :
    Forced S m (Icc 0 T) t (state a η χ ζ U) (eigen a)
      (forcing a η χ (w₀ t) (q₀ t) (E₀ t) ((F₀).lin t (E₀ t)) (J₀ t)) := by
  have hh := Amplify.sub_driven (Amplify.run_driven g₀ ht)
    (Amplify.model_driven ha he b X χ ζ S m (Icc 0 T) t)
  apply rows_forced ha (Y := fun s => spin (q₀ s) (E₀ s))
  apply driven ha (ha.plateau_pos he) η χ ζ
  intro i n hn d hd
  refine (hh i n hn d hd).congr_deriv ?_
  simp only [Pi.add_apply,Pi.sub_apply,Fast.System.react,Pi.smul_apply,smul_eq_mul,excess,
    actual,coefficients]
  ring

end Spin
end DelayedHopf
