module

public import HopfSolutions.Proof.AmpDrift

/-! The mixed and scalar contributions cancel with the exact forcing in the remaining equation. -/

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

local notation "F₀" => (actual a b η χ X)
local notation "P₀" => (plateau a η)
local notation "s₁" => (fromVertex a b η χ X)
local notation "z₀" => (Logistic.model a.p P₀ χ ζ)
local notation "U₀" => (fun s => single (z₀ s))
local notation "e₀" => (fun s => Logistic.defect a.p P₀ (s₁ s) (‖z₀ s‖^2))
local notation "G₀" => (fun s => single ((e₀ s:ℂ)*z₀ s))
local notation "Y₀" => (U - V - U₀)
local notation "E₀" => (fun s => total S m r (Y₀ s))
local notation "D₀" => (fun s => cubic (U s) - cubic (V s) - cubic (U₀ s))

lemma remove (F : Fast.System) (P Q J W : Jet) :
    (F.react P + F.feed) - (F.react Q + F.feed) - (F.react J - W) =
    F.react (P-Q-J) + W := by
  funext i n d
  simp only [Fast.System.react,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma residual (ha : a.Valid) (he : 0 < η) (h : Run a b η χ X S m P T U)
    (hg : (F₀).Solves m T₁ P V) (ht : t ∈ Icc 0 T) (hi : T ≤ T₁) :
    Driven F₀ S m (Icc 0 T) t Y₀ ((F₀).react (D₀ t) + G₀ t) := by
  have hh := sub_driven (run_driven h ht)
    (mixed_driven hg ht (Icc_subset_Icc_right hi) S)
  have hh' := sub_driven hh (model_driven ha he b X χ ζ S m (Icc 0 T) t)
  rw [remove] at hh'
  exact hh'

lemma residual_short (h : Short m (U t)) (hg : Short m (V t))
    (a : Data) (η χ : ℝ) (ζ : ℂ) :
    Short m (U t-V t-single (Logistic.model a.p (plateau a η) χ ζ t)) := by
  intro i n d hd
  simp [h i n d hd,hg i n d hd,single_above _ _ _ _ (show 0 < d by omega)]

lemma residual_budget (hr : 0 < r) (h : Kept S m (U t))
    (hg : Short m (V t)) (ht : Tail S m r ε (V t)) (hs : 0 ∈ S) :
    Budget m r (E₀ t+ε) (Y₀ t) := by
  apply bound_tail hr.le (residual_short h.1 hg _ _ _ _)
  intro i L hd
  apply le_trans _ (ht i L hd)
  apply Finset.sum_le_sum
  intro n hn
  have hh := Finset.disjoint_left.mp hd hn
  have h₁ : n ≠ 0 := fun he => hh (he.symm ▸ hs)
  simp [h.2 i n hh,single_vanish _ _ h₁,pnorm]

end Amplify
end DelayedHopf
