module

public import HopfSolutions.Proof.ReconSlope

/-! One angular moment suffices for the spatial derivative of the finite Taylor sum. -/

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

lemma row_grad (he : ShortRows m F) (hr : 0 < r) (N₀ n : ℤ) :
    pnorm m r (fun d => spaceD N₀ F d n) ≤
      (‖(N₀:ℂ)‖ + m/r) * (freq n * pnorm m r (fun d => F d n)) := by
  let P := fun d => F d n
  let z := Complex.I*((n:ℂ)*N₀)
  have hz : ‖z‖ ≤ ‖(N₀:ℂ)‖*freq n := by
    simp only [z,norm_mul,Complex.norm_I,one_mul,Complex.norm_intCast]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (abs_nonneg _)
  have hp : pnorm m r (gradient P) ≤ (m/r) * pnorm m r P := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hr,mul_comm,gradient_id (show P (m+1) = 0 from he _ (by omega) n)]
    exact moment_le hr.le m P
  change pnorm m r (z • P + gradient P) ≤ _ * (freq n * pnorm m r P)
  refine (pnorm_add hr.le ..).trans ?_
  rw [pnorm_scale,add_mul,← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right hz (pnorm_nn hr.le ..))
    (hp.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (pnorm_nn hr.le ..) (freq_one n)) (by positivity)))

lemma value_grad (he : ShortRows m F) (hm : moments 2 F) (hu : Bounded m r freq F 1)
    (hr : 0 < r) (hz : |Z| ≤ r) (N₀ X) :
    ‖value m N₀ X Z (spaceD N₀ F)‖ ≤ ‖(N₀:ℂ)‖ + m/r := by
  have hs := item_sum (m := m) (fun d _ => (hm.next N₀).sum d) N₀ X Z
  apply le_of_tendsto hs.norm
  apply Eventually.of_forall
  intro S
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ n ∈ S, (‖(N₀:ℂ)‖ + m/r)*(freq n * pnorm m r (fun d => F d n)) := by
      refine Finset.sum_le_sum fun n _ => ?_
      rw [item,norm_mul,phase_norm,one_mul]
      exact (eval_le hz ..).trans (row_grad he hr ..)
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_of_le_one_right (by positivity) (hu S)

end Rebuild
end DelayedHopf
