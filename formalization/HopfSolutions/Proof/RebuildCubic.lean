module

public import HopfSolutions.Proof.RebuildMultiply

/-! Projection error for the actual cubic of the sum, using reflected symmetry on the real axis. -/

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

lemma value_cubic (hl : Lines u) (hu : JetBound m r 1 u) (hr : 0 < r)
    (hx : ∀ n d, u .reflected n d = conj (u .direct (-n) d))
    (hz : |Z| ≤ r/2) (N₀ X) :
    let U := value m N₀ X Z (line u .direct)
    ‖value m N₀ X Z (line (cubic u) .direct) - (‖U‖^2 : ℝ)*U‖ ≤ 2*(1/2)^m := by
  let F := line u .direct
  let G := line u .reflected
  let V := value m N₀ X Z
  have hf : ∀ d, Summable (F d) := hl _
  have hg : ∀ d, Summable (G d) := hl _
  have hF := control hr.le hu .direct
  have hG := control hr.le hu .reflected
  have hv : ‖V F‖ ≤ 1 := value_le hF hr (by linarith) N₀ X
  have he : V G = conj (V F) := conj_value (fun d => funext fun n => hx n d) ..
  have ht : ‖V (product F G) - (‖V F‖ ^ 2 : ℝ)‖ ≤ (1/2)^m := by
    have hh := value_mul hf hg hF hG hr hz N₀ X
    change ‖V (product F G)-V F*V G‖ ≤ _ at hh
    simpa only [he,Complex.mul_conj,Complex.normSq_eq_norm_sq,one_mul] using hh
  have h₁ := value_mul hf (product_summed hf hg) hF
    (hF.product hG hr freq_one freq_one freq_one freq_mul) hr hz N₀ X
  have h₂ := mul_le_mul ht hv (norm_nonneg _) (by positivity)
  rw [← norm_mul,mul_one,sub_mul] at h₂
  dsimp only
  rw [Tracks.cubic_eq,line_triple hl hl hl]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (V (product F G)*V F) _).trans
  rw [mul_comm (V (product F G))]
  rw [mul_comm (V (product F G))] at h₂
  exact (add_le_add h₁ h₂).trans_eq (by ring)

lemma value_smul (c : ℂ) (m N₀ X Z F) :
    value m N₀ X Z (c • F) = c*value m N₀ X Z F := by
  have ht (p : ℤ → ℂ) : synth N₀ X Z (c • p) = c*synth N₀ X Z p := by
    rw [synth,synth,← tsum_mul_left]
    exact tsum_congr fun n => by simp [mul_left_comm]
  simp only [value,Pi.smul_apply,ht,eval,Finset.mul_sum,mul_assoc]

lemma value_add (hf : ∀ d, Summable (F d)) (hg : ∀ d, Summable (G d)) (m N₀ X Z) :
    value m N₀ X Z (F+G) = value m N₀ X Z F+value m N₀ X Z G := by
  have ht (d) : synth N₀ X Z (F d+G d) = synth N₀ X Z (F d)+synth N₀ X Z (G d) :=
    (HasSum.congr_fun ((synth_sum (hf d) N₀ X Z).add (synth_sum (hg d) N₀ X Z))
      (g := fun n => phase N₀ X Z n*(F d+G d) n) (fun n => by simp [mul_add])).tsum_eq
  simp only [value,Pi.add_apply,ht,eval,add_mul,Finset.sum_add_distrib]

lemma value_eq (h : ∀ d, d ≤ m → F d = G d) (N₀ X Z) :
    value m N₀ X Z F = value m N₀ X Z G := by
  unfold value eval
  exact Finset.sum_congr rfl fun d hd => by dsimp only; rw [h d (Nat.le_of_lt_succ (Finset.mem_range.mp hd))]

lemma value_central (a : Data) (m N₀ X Z) :
    value m N₀ X Z (central a X) = eval m Z (sourceTaylor a X) := by
  simp [value,synth,central,eval]

end Rebuild
end DelayedHopf
