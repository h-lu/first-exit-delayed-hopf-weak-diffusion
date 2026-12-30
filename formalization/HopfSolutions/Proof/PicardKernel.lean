module

public import HopfSolutions.Proof.PicardGain

/-! Scalar causal propagation for a radial or neutral source. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Picard

open Metric Persist
variable {a : Data} {η χ s t r R x y v δ A B C D H K M P : ℝ}
variable {X : Space} {f g : ℂ → ℂ} {u : Trajectory} {z w : ℂ} {n m : ℕ}

variable {d : Frame} {l : Filter Frame} {F G U W V : Family}
variable {k b : ℝ} {κ : Frame → ℝ} {φ ψ : ℝ → ℂ}

def kernel (k t s : ℝ) : ℂ := Real.exp (-k*(t-s))

def duhamel (k : ℝ) (φ : ℝ → ℂ) (t : ℝ) := ∫ s in (0:ℝ)..t, kernel k t s*φ s

def convolve (κ : Frame → ℝ) (F : Family) : Family :=
  fun d t z => duhamel (κ d) (fun s => F d s z) t

lemma kernel_norm (k t s) : ‖kernel k t s‖ = Real.exp (-k*(t-s)) := by
  rw [kernel,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]

lemma kernel_le (hk : 0 ≤ k) (hs : s ≤ t) : ‖kernel k t s‖ ≤ 1 := by
  rw [kernel_norm,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) (sub_nonneg.mpr hs)

lemma kernel_cont (k t) : Continuous (kernel k t) := by unfold kernel; fun_prop

lemma duhamel_zero (k φ) : duhamel k φ 0 = 0 := by simp [duhamel]

lemma duhamel_linear (hk : 0 ≤ k) (ht : 0 ≤ t) (hB : ∀ s ∈ Icc 0 t, ‖φ s‖ ≤ B) :
    ‖duhamel k φ t‖ ≤ B*t := by
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := B) ?_).trans_eq
  · rw [sub_zero,abs_of_nonneg ht]
  intro s hs
  rw [uIoc_of_le ht] at hs
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (kernel_le hk hs.2)).trans
    (hB _ (Ioc_subset_Icc_self hs))

lemma duhamel_damped (hk : 0 < k) (ht : 0 ≤ t) (hb : 0 ≤ B)
    (hB : ∀ s ∈ Icc 0 t, ‖φ s‖ ≤ B) :
    ‖duhamel k φ t‖ ≤ B/k := by
  have hh := Tracks.pay (k:ℂ) (B/k) 0 0 t (div_nonneg hb hk.le)
  simp only [Complex.ofReal_re,Tracks.pace,zero_mul,Real.exp_zero,mul_one,
    add_zero,div_mul_cancel₀ _ hk.ne'] at hh
  refine le_trans ?_ hh
  refine intervalIntegral.norm_integral_le_of_norm_le ht
    (Eventually.of_forall fun s hs => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [norm_mul,kernel_norm]
  exact mul_le_mul_of_nonneg_left (hB _ (Ioc_subset_Icc_self hs)) (Real.exp_pos _).le

end Picard
end DelayedHopf
