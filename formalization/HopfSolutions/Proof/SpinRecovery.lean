module

public import HopfSolutions.Proof.SpinSource

/-! Returning from rotating coordinates to the jet distance and nonzero frequency mass. -/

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
local notation "D₁" => (fun s => total S m r (Y₀ s))
local notation "H₁" => (fun s => high S m r (Y₀ s))

lemma high_diff (S m r P z₀) :
    high S m r (P-single z₀) = high S m r P := by
  apply total_congr
  intro i n hn d _
  simp only [Pi.sub_apply,single_vanish _ _ (Finset.mem_erase.mp hn).1,Pi.zero_apply,sub_zero]

lemma high_upper (ha : a.Valid) (hc : |χ| ≤ 1) (hr : 0 ≤ r) :
    H₁ t ≤ 4*high S m r (U t) := by
  rw [← high_diff _ _ _ _ (Z₀ t)]
  exact total_upper ha hc hr (Logistic.turn_norm ..) _ _ _

lemma high_lower (ha : a.Valid) (hc : |χ| ≤ 1) (hr : 0 ≤ r) :
    high S m r (U t) ≤ cond a*H₁ t := by
  rw [← high_diff _ _ _ _ (Z₀ t)]
  exact total_lower ha hc hr (Logistic.turn_norm ..) _ _ _

lemma recover (ha : a.Valid) (hc : |χ| ≤ 1) (hr : 0 ≤ r)
    (hs : 0 ∈ S) (hu : Kept S m (U t)) :
    Budget m r (cond a*D₁ t) (E₀ t) := by
  have hq := single_kept hs m (Z₀ t)
  have hh : Kept S m (E₀ t) := by
    refine ⟨((budget hr hu).sub hr (budget hr hq)).cut,?_⟩
    intro i n hn
    simp only [Pi.sub_apply,hu.2 i n hn,hq.2 i n hn,sub_zero]
  exact (budget hr hh).le (total_lower ha hc hr (Logistic.turn_norm ..) _ _ _)

lemma size (ha : a.Valid) (hc : |χ| ≤ 1) (hr : 0 ≤ r)
    (hs : 0 ∈ S) (hu : Kept S m (U t)) (hz : ‖Z₀ t‖ ≤ 2) (hd : D₁ t ≤ 1) :
    Budget m r (2 + cond a) (U t) := by
  have hh := (recover (η := η) (ζ := ζ) ha hc hr hs hu).add hr (single_budget m r (Z₀ t))
  rw [sub_add_cancel] at hh
  exact hh.le (by linarith only [hz,mul_le_of_le_one_right (cond_pos ha).le hd])


lemma continuous (ha : a.Valid) (he : 0 < η) (g₀ : Run a b η χ X S m P T U)
    (hi : I ⊆ Icc 0 T) :
    ContinuousOn (fun s => total S₀ m r (Y₀ s)) I := by
  apply total_cont
  intro i n d
  have hh (j : Channel) : ContinuousOn (fun s => spin (q₀ s) (E₀ s) j n d) I := by
    refine ContinuousOn.mul (f := fun s => j.coeff (conj (q₀ s)))
      (fun t _ => (phase_deriv ha.p_pos (ha.plateau_pos he) χ ζ t j).continuousAt.continuousWithinAt)
      (((g₀.cont j n d).mono hi).sub ?_)
    exact fun t _ => (single_deriv (Logistic.model_deriv ha.p_pos (ha.plateau_pos he)
      0 χ ζ t) j n d).continuousAt.continuousWithinAt
  exact (continuousOn_const.mul (hh i)).add (continuousOn_const.mul (hh i.other))

end Spin
end DelayedHopf
