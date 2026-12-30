module

public import HopfSolutions.Proof.BandReference

/-! Subtracting evolutions at the level of their coefficient derivatives. -/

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

lemma sub_driven (h : Driven F S m I t U P) (g₀ : Driven F S m I t V Q) :
    Driven F S m I t (U-V) (P-Q) := by
  intro i n hn d hd
  have hh := (h i n hn d hd).sub (g₀ i n hn d hd)
  simp only [Pi.sub_apply] at hh ⊢
  rw [Fast.System.lin_sub]
  convert hh using 1
  simp only [Pi.add_apply,Pi.sub_apply]
  ring

lemma mixed_driven (h : F.Solves m T₁ P V) (ht : t ∈ I) (hi : I ⊆ Icc 0 T₁) (S) :
    Driven F S m I t V (F.react (cubic (V t))+F.feed) := by
  intro i n _ d hd
  simpa only [Fast.System.load,add_assoc] using ((h i n d hd).2 t (hi ht)).mono hi

local notation "F₀" => (actual a b η χ X)
local notation "P₀" => (plateau a η)
local notation "s₁" => (fromVertex a b η χ X)
local notation "z₀" => (Logistic.model a.p P₀ χ ζ)
local notation "U₀" => (fun s => single (z₀ s))
local notation "e₀" => (fun s => Logistic.defect a.p P₀ (s₁ s) (‖z₀ s‖^2))
local notation "G₀" => (fun s => single ((e₀ s:ℂ)*z₀ s))

lemma run_driven (h : Run a b η χ X S m P T U) (ht : t ∈ Icc 0 T) :
    Driven F₀ S m (Icc 0 T) t U ((F₀).react (cubic (U t))+(F₀).feed) := by
  intro i n hn d hd
  simpa only [Fast.System.load,add_assoc] using h.fast ht i hn hd

lemma model_driven (ha : a.Valid) (he : 0 < η) (b : Setup) (X : Space)
    (χ : ℝ) (ζ : ℂ) (S m I t) :
    Driven (actual a b η χ X) S m I t
      (fun s => single (Logistic.model a.p P₀ χ ζ s))
      ((actual a b η χ X).react (cubic (single (Logistic.model a.p P₀ χ ζ t))) -
        single ((Logistic.defect a.p P₀ (fromVertex a b η χ X t)
          (‖Logistic.model a.p P₀ χ ζ t‖^2):ℂ)*Logistic.model a.p P₀ χ ζ t)) := by
  intro i n _ d _
  have hh := (single_deriv
    (Logistic.model_deriv ha.p_pos (ha.plateau_pos he) (fromVertex a b η χ X t) χ ζ t)
    i n d).hasDerivWithinAt (s := I)
  rw [← single_sub] at hh
  erw [← plain_single a b η χ X t (Logistic.model a.p P₀ χ ζ t)] at hh
  simp only [plain,Pi.add_apply,Pi.sub_apply,add_sub_assoc] at hh ⊢
  exact hh

end Amplify
end DelayedHopf
