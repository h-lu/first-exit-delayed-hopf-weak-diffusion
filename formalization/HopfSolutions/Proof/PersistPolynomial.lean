module

public import HopfSolutions.Proof.PersistPower

/-! Complex polynomial representing the zero Fourier mode on the reconstruction patch. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Persist

open Logistic
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X Y : Space} {u : Trajectory} {d m n : ℕ} {V : Variations} {J : Covers}
variable {P h ε δ C H h₀ h₁ g₀ C₀ C₁ C₅ K₀ K₁ M₀ M₁ D₀ ρ₀ : ℝ}
variable {U : ℝ → Jet} {S : Finset ℤ} {ζ ξ : ℂ} {f g : ℂ → ℂ}

open Growth Tracks Passage Spectral Fast Band

def poly (m : ℕ) (W : Jet) (z : ℂ) :=
  ∑ i ∈ Finset.range (m+1), W .direct 0 i * z^i

lemma poly_center (m W) : poly m W 0 = Spin.center W := by
  rw [poly,Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp [Spin.center]
  intro i _ hi
  simp [zero_pow hi]

lemma poly_entire (m W) : Differentiable ℂ (poly m W) := by
  unfold poly
  fun_prop

lemma poly_bound {W : Jet} (hr : 0 ≤ r) (hw : Budget m r A W) (hz : ‖ζ‖ ≤ r) :
    ‖poly m W ζ‖ ≤ A := by
  apply (norm_sum_le ..).trans
  apply le_trans _ ((le_mul_of_one_le_left (pnorm_nn hr m _) (freq_one 0)).trans
    (hw.mode .direct 0))
  exact Finset.sum_le_sum fun i _ => by
    rw [norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz i) (norm_nonneg _)

lemma poly_shift (W m ζ ξ) :
    poly m (W-single ξ) ζ = poly m W ζ - ξ := by
  have h : poly m (single ξ) ζ = ξ := by
    simp [poly,single_zero,Taylor.flat,Channel.coeff]
  calc
    _ = poly m W ζ - poly m (single ξ) ζ := by simp [poly,sub_mul,Finset.sum_sub_distrib]
    _ = _ := by rw [h]

lemma shift_bound (g : (Spin.Stage a b η χ u X V K M v (1/4) x T (Fast.selected a b η χ u X) (Fast.solution a b η χ u X) S U)) (hz : ‖ζ‖ ≤ (Fast.width η)) :
    ‖poly (smallDegree η) (U T) ζ - (Logistic.model a.p (plateau a η) χ (Amplify.origin a b η χ u X)) T‖ ≤ (Spin.cond a*Spin.boundCost a K M v)*(η^(1/4:ℝ)) := by
  rw [← poly_shift]
  exact poly_bound g.input.mixed.radius.le (g.distance ⟨g.start.2,le_rfl⟩) hz

end Persist
end DelayedHopf
