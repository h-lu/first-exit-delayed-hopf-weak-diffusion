module

public import HopfSolutions.Proof.AmpProjection
public import HopfSolutions.Proof.OscTail

/-! The exact initial mass after removing the constant mode is the prescribed variation. -/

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

open DelayedHopf.Oscillation

lemma tail_eq (he : 0 < η) (P : Jet) (V : ℝ → Jet) (ζ i) :
    tailNorm m₁ r₁ ((P - V 0 - single ζ) i 0) =
      a₁ * tailNorm m₁ r₁ (Fast.mismatch η P (V 0) i) := by
  rw [tailNorm,tailNorm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hd' : 0 < d := (Finset.mem_Icc.mp hd).1
  have hh : 0 < a₁ := by positivity
  simp only [Pi.sub_apply,single_above _ _ _ _ hd',sub_zero,Fast.mismatch,norm_div,
    Complex.norm_real,Real.norm_of_nonneg hh.le]
  rw [← mul_assoc,mul_div_cancel₀ _ hh.ne']

lemma coefficient (hp : rev P = P) (hv : rev Q = Q) (hζ : P .direct 0 0 - Q .direct 0 0 = ζ)
    (i : Channel) : (P-Q) i 0 0 = i.coeff ζ := by
  cases i with
  | direct => exact hζ
  | reflected =>
    have hh (J : Jet) (h : rev J = J) : J .reflected 0 0 = conj (J .direct 0 0) := by
      simpa only [rev,Channel.other,neg_zero] using
        (congrFun (congrFun (congrFun h .reflected) 0) 0).symm
    simp only [Pi.sub_apply,hh P hp,hh Q hv,Channel.coeff,← hζ,map_sub]

lemma initial_eq (he : 0 < η) (hp : rev P = P) (hv : rev (V 0) = V 0)
    (hζ : P .direct 0 0 - V 0 .direct 0 0 = ζ)
    (h : (F₀).Solves m₁ T₀ P V) (hs : 0 ∈ S) :
    total S m₁ r₁ (P - V 0 - single ζ) = a₁ * variation η P V := by
  rw [total,Finset.sum_eq_single_of_mem 0 hs]
  · rw [jet_eq,show freq 0 = 1 by simp [freq],one_mul,one_mul,
      norm_split,norm_split,tail_eq he,tail_eq he,variation_eq,mul_add]
    simp only [Pi.sub_apply,single_const,show ∀ i, P i 0 0 - V 0 i 0 0 = i.coeff ζ from
      coefficient hp hv hζ,sub_self,norm_zero,zero_add]
  intro n _ hn
  unfold jetMass
  have hx (i d) (hd : d ≤ m₁) : V 0 i n d = P i n d := by
    simpa only [Fast.start,datum,ite_eq_right hn] using (h i n d hd).1
  rw [Finset.sum_eq_zero,mul_zero]
  intro d hd
  simp [single_vanish _ _ hn,hx _ _ (Nat.le_of_lt_succ (Finset.mem_range.mp hd))]

end Amplify
end DelayedHopf
