module

public import HopfSolutions.Proof.RebuildFinal
public import HopfSolutions.Proof.CompareUniform

/-! Continuity and finiteness of Fourier reconstruction for fixed Taylor degree. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Rebuild

open Growth Tracks Passage Spectral Wiener Cells

variable {a : Data} {b : Setup} {η χ r R Z x y t s A B C D K : ℝ}
variable {m d k : ℕ} {i : Channel} {n j : ℤ} {X : Space} {P Q : ℕ → ℂ}
variable {p q : ℤ → ℂ} {u v : Jet} {J W : ℂ → Jet} {z w : ℂ}
variable {N₀ : ℤ} {F G H : ℕ → ℤ → ℂ}
variable {c : Coeff} {χ₀ : ℝ} {T : Frame} {G₀ : Trace}
variable {w₀ Y H₀ L₀ : ℝ} {u₀ : Trajectory} {A₀ : Waves} {P₀ : DiskFlow.Pair}
variable {D₀ r₀ : ℝ}

lemma value_cont (hu : Bound u A) (m N₀ X i) :
    Continuous (fun Z => value m N₀ X Z (line u i)) := by
  unfold value eval
  apply continuous_finsetSum
  intro d _
  apply Continuous.mul _ (by fun_prop)
  apply continuous_tsum (u := fun n => ‖u i n d‖) _ (hu.sum i d).norm
  · intro n Z; simp [line]
  · intro n
    exact (continuous_iff_continuousAt.mpr (fun Z =>
      (phase_d N₀ X Z n).continuousAt)).mul continuous_const

lemma value_finite (hu : Bound u A) (hz : |Z| ≤ 1) (m N₀ X i) :
    ‖value m N₀ X Z (line u i)‖ ≤ ((m:ℝ)+1)*(A*totalMass) := by
  refine (eval_le hz m _).trans ?_
  have h (d : ℕ) : ‖synth N₀ X Z (line u i d)‖ ≤ A*totalMass := by
    have hb : ∀ n, ‖phase N₀ X Z n * line u i d n‖ ≤ A * sqTail n := fun n => by
      simpa only [phase_norm,norm_mul,one_mul,line] using hu i n d
    have hs := (sqTail_sum.mul_left A).of_nonneg_of_le (fun n => norm_nonneg _) hb
    exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hb (sqTail_sum.mul_left A)).trans_eq
      (tsum_mul_left ..))
  calc
    _ ≤ ∑ _ ∈ Finset.range (m+1), A*totalMass := Finset.sum_le_sum fun d _ => by
      simpa only [one_pow,mul_one] using h d
    _ = _ := by simp

end Rebuild
end DelayedHopf
