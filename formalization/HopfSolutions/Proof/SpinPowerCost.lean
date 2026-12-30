module

public import HopfSolutions.Proof.SpinCorrection

/-! Coefficients for the intensity inequality, separating constant and transient forcing. -/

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

def slowCost (a : Data) (A K : ℝ) := (2*A*(2*‖(a.D:ℂ)*a.Λ‖*A+K)+8*K)/(2*a.p)
def fastCost (a : Data) (A K v H : ℝ) := 2*A*(K*(6*A*H^2))+8*residualCost a v
def radialCost (a : Data) (A K v H : ℝ) :=
  2*(K+a.B + 2*(a.B+4*(v⁻¹)^2)+(A+2)*H)

lemma cost_nn (ha : a.Valid) (hA : 0 ≤ A) (hK : 0 ≤ K) (hH : 0 ≤ H) (v) :
    0 ≤ slowCost a A K ∧ 0 ≤ fastCost a A K v H ∧ 0 ≤ radialCost a A K v H := by
  have := ha.p_pos
  have := ha.B_pos
  unfold slowCost fastCost radialCost residualCost
  exact ⟨by positivity,by positivity,by positivity⟩

lemma power_cost (ha : a.Valid) (he : η ∈ Ioc 0 1)
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hg : y ≤ H^2*η*fall a.p (t-x))
    (hr : z ≤ 2*‖(a.D:ℂ)*a.Λ‖*A*(η*√η) + K*(6*A*y) + η^2*K)
    (hd : w ≤ K*η^2 + residualCost a v*η*fall a.p (t-x)) :
    2*A*z + 8*w ≤ supply (2*a.p) (fastCost a A K v H*η) (slowCost a A K*(η*√η)) x t := by
  have h₂ : η^2*K ≤ η*√η*K := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Fast.eta_sqrt he) he.1.le) hK
  have hh := hr.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hg (by positivity)) hK)) h₂)
  have hp := ha.p_pos
  rw [supply,← neg_mul (2:ℝ) a.p,← fall]
  unfold slowCost fastCost
  rw [← mul_assoc (2*a.p),mul_div_cancel₀ _ (by positivity : 2*a.p ≠ 0)]
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*A by positivity),hd,h₂]


lemma radial_cost (ha : a.Valid) (he : η ∈ Ioc 0 1)
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hH : 0 ≤ H) (hα : α ∈ Ioc 0 (1/4))
    (hs : |s - plateau a η| ≤ K*η^2)
    (hw : |a.p-w| ≤ a.B*η + 4*(v⁻¹)^2*fall a.p (t-x))
    (hd : |z-w| ≤ (A+2)*(H*η^α)) :
    2*(s-z-w) ≤ -(2*a.p)+scale a.p (radialCost a A K v H) (η^(α/2)) (t-x) := by
  obtain ⟨he',h₁,h₂,_⟩ := hierarchy he hα
  let Y := η^(α/2) + fall a.p (t-x)
  have h₃ := h₂.trans (le_add_of_nonneg_right (fall_pos a.p (t-x)).le)
  have hf : fall a.p (t-x) ≤ Y := le_add_of_nonneg_left (Real.rpow_nonneg he.1.le _)
  have h₄ := he'.trans (h₁.trans h₃)
  have h₅ := (show η^2 ≤ η by nlinarith only [he.1,he.2]).trans h₄
  have h₆ := (le_abs_self _).trans (hs.trans (mul_le_mul_of_nonneg_left h₅ hK))
  have h₇ := (le_abs_self _).trans (hw.trans (add_le_add
    (mul_le_mul_of_nonneg_left h₄ ha.B_pos.le) (mul_le_mul_of_nonneg_left hf (by positivity))))
  have h₈ := (neg_le_abs _).trans (hd.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₃ hH) (by positivity)))
  have h₉ := mul_le_mul_of_nonneg_left h₄ ha.B_pos.le
  unfold plateau at h₆
  unfold Y at h₇
  unfold scale radialCost
  linarith only [h₆,h₇,h₈,h₉]

end Spin
end DelayedHopf
