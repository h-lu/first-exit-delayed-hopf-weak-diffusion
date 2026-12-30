module

public import HopfSolutions.Proof.RebuildProduct

/-! The full angular Cauchy product through degree m, evaluated at the actual physical angle. -/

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

def collapsed (N₀ : ℤ) (X : Space) (Z : ℝ) (F : ℕ → ℤ → ℂ) (d : ℕ) :=
  synth N₀ X Z (F d)

lemma synth_finite {ι : Type*} (S : Finset ι) {f : ι → ℤ → ℂ}
    (h : ∀ j ∈ S, Summable (f j)) (N₀ X Z) :
    synth N₀ X Z (∑ j ∈ S, f j) = ∑ j ∈ S, synth N₀ X Z (f j) := by
  have ht := hasSum_sum (s := S) (f := fun j n => phase N₀ X Z n * f j n)
    (a := fun j => synth N₀ X Z (f j)) (fun j hj => synth_sum (h j hj) N₀ X Z)
  simpa only [synth,Finset.sum_apply,Finset.mul_sum] using ht.tsum_eq

lemma collapse_product (hf : ∀ d, Summable (F d)) (hg : ∀ d, Summable (G d)) (N₀ X Z) :
    collapsed N₀ X Z (product F G) = times (collapsed N₀ X Z F) (collapsed N₀ X Z G) := by
  funext d
  rw [collapsed,product,synth_finite _ (fun j _ => conv_summable (hf _) (hg _)),times]
  exact Finset.sum_congr rfl fun j _ => synth_conv (hf _) (hg _) ..

lemma collapsed_bound (hf : Bounded m r freq F A) (hr : 0 < r) (N₀ X Z) :
    pnorm m r (collapsed N₀ X Z F) ≤ A := by
  apply le_trans _ (hf.total hr.le freq_one)
  apply Finset.sum_le_sum
  intro d hd
  have hd' := Nat.le_of_lt_succ (Finset.mem_range.mp hd)
  have hs := synth_sum (hf.summed hr freq_one hd') N₀ X Z
  apply le_of_tendsto ((Tendsto.norm hs).mul_const (r^d))
  apply Eventually.of_forall
  intro S
  have hp := hf.sizes hr.le freq_one hd'
  apply le_trans _ (hp.sum_le_tsum S (fun n _ => size_nn hr.le freq_one _ _ n))
  apply (mul_le_mul_of_nonneg_right (norm_sum_le ..) (pow_pos hr _).le).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro n _
  rw [norm_mul,phase_norm,one_mul,size]
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (norm_nonneg _) (freq_one _)) (pow_pos hr _).le

lemma value_mul (hf : ∀ d, Summable (F d)) (hg : ∀ d, Summable (G d))
    (hu : Bounded m r freq F A) (hv : Bounded m r freq G B)
    (hr : 0 < r) (hz : |Z| ≤ r/2) (N₀ X) :
    ‖value m N₀ X Z (product F G) - value m N₀ X Z F * value m N₀ X Z G‖ ≤ A*B*(1/2)^m := by
  change ‖eval m Z (collapsed N₀ X Z (product F G)) - _‖ ≤ _
  rw [collapse_product hf hg]
  exact (eval_times hz _ _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (collapsed_bound hu hr N₀ X Z) (collapsed_bound hv hr N₀ X Z)
      (pnorm_nn hr.le _ _) hu.nn) (by positivity))

lemma conj_value (he : ∀ d, G d = Spectral.mirror (F d)) (m N₀ X Z) :
    value m N₀ X Z G = conj (value m N₀ X Z F) := by
  simp only [value,eval,he,synth_mirror,map_sum,map_mul,map_pow,Complex.conj_ofReal]

end Rebuild
end DelayedHopf
