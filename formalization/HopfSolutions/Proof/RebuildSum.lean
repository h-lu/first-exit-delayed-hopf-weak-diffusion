module

public import HopfSolutions.Proof.RebuildEval

/-! Angular synthesis on the real displacement, with multiplication, reversal and Taylor projection. -/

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

def phase (N₀ : ℤ) (X : Space) (Z : ℝ) (n : ℤ) := fourier (n*N₀) (X+(Z:Space))

def synth (N₀ : ℤ) (X : Space) (Z : ℝ) (p : ℤ → ℂ) := ∑' n, phase N₀ X Z n*p n

def value (m : ℕ) (N₀ : ℤ) (X : Space) (Z : ℝ) (F : ℕ → ℤ → ℂ) :=
  eval m Z (fun d => synth N₀ X Z (F d))

def item (m : ℕ) (N₀ : ℤ) (X : Space) (Z : ℝ) (F : ℕ → ℤ → ℂ) (n : ℤ) :=
  phase N₀ X Z n * eval m Z (fun d => F d n)

@[simp] lemma phase_norm (N₀ X Z n) : ‖phase N₀ X Z n‖ = 1 := norm_wave ..
@[simp] lemma phase_zero (N₀ X Z) : phase N₀ X Z 0 = 1 := by simp [phase]
lemma phase_add (N₀ X Z n j) : phase N₀ X Z (n+j) = phase N₀ X Z n * phase N₀ X Z j := by
  rw [phase,add_mul,fourier_add]; rfl

lemma phase_neg (N₀ X Z n) : phase N₀ X Z (-n) = conj (phase N₀ X Z n) := by
  rw [phase,neg_mul,fourier_neg]; rfl

lemma synth_sum (hp : Summable p) (N₀ X Z) :
    HasSum (fun n => phase N₀ X Z n*p n) (synth N₀ X Z p) :=
  (hp.norm.of_norm_bounded (f := fun n => phase N₀ X Z n*p n)
    fun n => by rw [norm_mul,phase_norm,one_mul]).hasSum

lemma synth_conv (hp : Summable p) (hq : Summable q) (N₀ X Z) :
    synth N₀ X Z (conv p q) = synth N₀ X Z p * synth N₀ X Z q := by
  have hu := synth_sum hp N₀ X Z
  have hv := synth_sum hq N₀ X Z
  apply (synth_sum (conv_summable hp hq) N₀ X Z).unique
  apply ((hu.mul hv (prod_summable hu.summable hv.summable)).tsum_fiberwise total).congr_fun
  intro n
  rw [conv_fiber,← tsum_mul_left]
  exact tsum_congr fun b => by
    rw [show phase N₀ X Z n = _ from (congrArg (phase N₀ X Z) (fiber_sum b).symm).trans
      (phase_add ..)]
    ring

lemma synth_mirror (N₀ X Z p) :
    synth N₀ X Z (Spectral.mirror p) = conj (synth N₀ X Z p) := by
  rw [synth,synth,Complex.conj_tsum,← (Equiv.neg ℤ).tsum_eq]
  simp [Spectral.mirror,phase_neg]

lemma item_sum (hf : ∀ d, d ≤ m → Summable (F d)) (N₀ X Z) :
    HasSum (item m N₀ X Z F) (value m N₀ X Z F) := by
  have h (d : ℕ) (hd : d ∈ Finset.range (m+1)) :=
    (synth_sum (hf d (Nat.le_of_lt_succ (Finset.mem_range.mp hd))) N₀ X Z).mul_right ((Z:ℂ)^d)
  unfold value eval
  apply (hasSum_sum (s := Finset.range (m+1)) (f := fun d n => phase N₀ X Z n * F d n * (Z:ℂ)^d)
    (a := fun d => synth N₀ X Z (F d)*(Z:ℂ)^d) h).congr_fun
  intro n
  simp [item,eval,Finset.mul_sum,mul_assoc]

lemma value_le (hf : Bounded m r freq F A) (hr : 0 < r) (hz : |Z| ≤ r) (N₀ X) :
    ‖value m N₀ X Z F‖ ≤ A := by
  have hs := item_sum (fun _ hd => hf.summed hr freq_one hd) N₀ X Z
  apply le_of_tendsto hs.norm
  apply Eventually.of_forall
  intro S
  apply (norm_sum_le ..).trans
  apply le_trans _ (hf S)
  apply Finset.sum_le_sum
  intro n _
  rw [item,norm_mul,phase_norm,one_mul]
  exact (eval_le hz _ _).trans (le_mul_of_one_le_left (pnorm_nn hr.le _ _) (freq_one _))

end Rebuild
end DelayedHopf
