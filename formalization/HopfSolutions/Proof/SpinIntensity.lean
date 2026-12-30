module

public import HopfSolutions.Proof.SpinCenterCost

/-! Exact derivative of the intensity discrepancy and support at its zeros. -/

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

def intensity (a : Data) (η χ : ℝ) (ζ : ℂ) (U : ℝ → Jet) (t : ℝ) :=
  ‖center (U t)‖^2-‖Logistic.model a.p (plateau a η) χ ζ t‖^2

def sourcePower (ξ z₀ ζ : ℂ) (e : ℝ) :=
  2*inner ℝ ξ z₀ + 2*e*‖ζ‖^2

lemma scalar_dot (s χ : ℝ) (ξ : ℂ) :
    inner ℝ ξ (scalar s χ ξ) = (s-‖ξ‖^2)*‖ξ‖^2 := by
  rw [scalar,DampingEnergy.dot_mul,← Complex.ofReal_pow]
  simp [beta,-Complex.ofReal_pow]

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

lemma intensity_deriv (ha : a.Valid) (he : 0 < η)
    (g₀ : Run a b η χ X S m P T U) (hs : 0 ∈ S) (ht : t ∈ Icc 0 T) :
    HasDerivAt (intensity a η χ ζ U)
      (2*(s₁ t-‖center (U t)‖^2-w₀ t)*intensity a η χ ζ U t +
        sourcePower (center (U t)) (rest a η χ X (U t)) (Z₀ t) (e₀ t)) t := by
  have h₁ := (center_deriv g₀ hs ht).norm_sq
  have h₂ := (Logistic.model_deriv ha.p_pos (ha.plateau_pos he) (s₁ t) χ ζ t).norm_sq
  change HasDerivAt _ (2 * inner ℝ (Z₀ t) (scalar (s₁ t) χ (Z₀ t) - (e₀ t:ℂ)*Z₀ t)) t at h₂
  rw [inner_add_right,scalar_dot] at h₁
  rw [inner_sub_right,scalar_dot,DampingEnergy.dot_mul,Complex.ofReal_re] at h₂
  refine (h₁.sub h₂).congr_deriv ?_
  unfold sourcePower intensity
  ring

lemma abs_support {f₀ : ℝ → ℝ} (hd : HasDerivAt f₀ (c*f₀ t+e) t) (I : Set ℝ) :
    Support (fun t => |f₀ t|) I t (c*|f₀ t|+|e|) := by
  by_cases ht : 0 ≤ f₀ t
  · exact ⟨_,_,hd.hasDerivWithinAt,(abs_of_nonneg ht).symm,fun _ _ => le_abs_self _,
      by rw [abs_of_nonneg ht]; exact add_le_add le_rfl (le_abs_self _)⟩
  have hu := abs_of_neg (lt_of_not_ge ht)
  refine ⟨_,_,hd.neg.hasDerivWithinAt,hu.symm,fun _ _ => neg_le_abs _,?_⟩
  rw [hu]
  linarith only [neg_le_abs e]


lemma power_le (hx : ‖ξ‖ ≤ A) (hy : ‖ζ‖ ≤ 2) (z₀ : ℂ) (e : ℝ) :
    |sourcePower ξ z₀ ζ e| ≤ 2*A*‖z₀‖ + 8*|e| := by
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_nonneg (sq_nonneg ‖ζ‖)]
  apply add_le_add
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm ..).trans
      (mul_le_mul_of_nonneg_right hx (norm_nonneg _))) (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left
    (show ‖ζ‖^2 ≤ 4 by nlinarith [norm_nonneg ζ]) (abs_nonneg e)]

lemma intensity_le (hr : 0 < r) (hp : Budget m r A (U t)) (hz : ‖Z₀ t‖ ≤ 2)
    (hd : Budget m r D (E₀ t)) :
    |intensity a η χ ζ U t| ≤ (A+2)*D := by
  have h₁ : ‖center (U t)-Z₀ t‖ ≤ D := by
    simpa [center,single_const,Channel.coeff] using center_le hr hd
  rw [intensity,sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul (add_le_add (center_le hr hp) hz)
    ((abs_norm_sub_norm_le _ _).trans h₁) (abs_nonneg _) (by have := hp.nn; positivity)

end Spin
end DelayedHopf
