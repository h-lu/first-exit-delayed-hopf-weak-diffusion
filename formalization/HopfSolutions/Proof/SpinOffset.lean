module

public import HopfSolutions.Proof.SpinBias

/-! Joint contribution of detuning, displacement of the plateau and angular coupling. -/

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

def offset (a : Data) (η χ w : ℝ) (P : Jet) : Jet := fun i n d =>
  (detune a η i n + ((a.p-w:ℝ):ℂ))*P i n d +
  mismatch a χ w i n * (P i n d + P i.other n d)

def fee (a : Data) (η χ w : ℝ) (n : ℤ) :=
  heatCost₀ a η*square n + 2*phaseCost χ n + 5*|a.p-w|

lemma offset_row (ha : a.Valid) (hc : |χ| ≤ 1) (η w P i n d) :
    ‖offset a η χ w P i n d‖ ≤
      (heatCost₀ a η*square n + |a.p-w|)*‖P i n d‖ +
      (phaseCost χ n + 2*|a.p-w|)*(‖P i n d‖ + ‖P i.other n d‖) := by
  apply (norm_add_le _ _).trans
  simp only [norm_mul]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (norm_add_le _ _).trans
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact add_le_add (heat_error _ _ _ _) le_rfl
  · exact mul_le_mul (mismatch_le ha hc w i n) (norm_add_le _ _) (norm_nonneg _)
      (add_nonneg (phase_nn ..) (by positivity))

lemma offset_mass (ha : a.Valid) (hc : |χ| ≤ 1) (hr : 0 ≤ r) (η w P m n) :
    jetMass m r (offset a η χ w P) n ≤ fee a η χ w n * jetMass m r P n := by
  apply transfer hr
  intro d
  apply (add_le_add (offset_row ha hc η w P .direct n d)
    (offset_row ha hc η w P .reflected n d)).trans_eq
  simp only [Channel.other,fee]
  ring

end Spin
end DelayedHopf
