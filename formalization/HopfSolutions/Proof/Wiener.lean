module

public import HopfSolutions.Proof.Convolution

/-! Uniform summable majorants for polynomial moments on the observation window. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Wiener


abbrev Family := ℝ → ℤ → ℂ
def wt (j : ℤ) := 1 + |(j:ℝ)|
def Major (a : Data) (f : Family) (d : ℕ) : Prop :=
  ∃ m : ℤ → ℝ, Summable m ∧ ∀ j, ∀ s ∈ a.window, wt j^d * ‖f s j‖ ≤ m j
def coeffs (u : Trajectory) : Family := fun s => fourierCoeff (u s)
def Regular (a : Data) (u : Trajectory) (d : ℕ) := Major a (coeffs u) d

lemma wt_one (j : ℤ) : 1 ≤ wt j := le_add_of_nonneg_right (abs_nonneg _)
lemma wt_pos (j : ℤ) : 0 < wt j := zero_lt_one.trans_le (wt_one j)

lemma wt_mul (i j : ℤ) : wt (i+j) ≤ wt i * wt j := by
  unfold wt
  rw [Int.cast_add]
  nlinarith [abs_add_le (i:ℝ) (j:ℝ),mul_nonneg (abs_nonneg (i:ℝ)) (abs_nonneg (j:ℝ))]

variable {a : Data} {f g : Family} {d e : ℕ} {u v : Trajectory} {s : ℝ}

lemma Major.mono (hf : Major a f d) (he : e ≤ d) : Major a f e := by
  obtain ⟨m,hm,hb⟩ := hf
  exact ⟨m,hm,fun j s hs => (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (wt_one _) he) (norm_nonneg _)).trans (hb j s hs)⟩

lemma Major.summable (hf : Major a f d) (hs : s ∈ a.window) : Summable (f s) := by
  obtain ⟨m,hm,hb⟩ := hf.mono (Nat.zero_le d)
  exact hm.of_norm_bounded fun j => by simpa only [pow_zero,one_mul] using hb j _ hs

lemma Major.add (hf : Major a f d) (hg : Major a g d) : Major a (f+g) d := by
  obtain ⟨m,hm,hb⟩ := hf
  obtain ⟨n,hn,hc⟩ := hg
  refine ⟨_,hm.add hn,fun j s hs => ?_⟩
  refine (mul_le_mul_of_nonneg_left (norm_add_le (f s j) (g s j))
    (pow_nonneg (wt_pos j).le d)).trans ?_
  rw [mul_add]
  exact add_le_add (hb j _ hs) (hc j _ hs)

lemma Major.mul (hf : Major a f d) {b : Family} {B : ℝ}
    (hb : ∀ j, ∀ s ∈ a.window, ‖b s j‖ ≤ B) :
    Major a (fun s j => b s j * f s j) d := by
  obtain ⟨m,hm,ht⟩ := hf
  refine ⟨_,hm.mul_left B,fun j s hs => ?_⟩
  rw [norm_mul,mul_left_comm]
  exact mul_le_mul (hb j s hs) (ht j s hs)
    (mul_nonneg (pow_nonneg (wt_pos _).le _) (norm_nonneg _)) ((norm_nonneg _).trans (hb j s hs))

lemma Major.mul_const (hf : Major a f d) (b : ℂ) :
    Major a (fun s j => b * f s j) d :=
  hf.mul (b := fun _ _ => b) (B := ‖b‖) fun _ _ _ => le_rfl

lemma Major.convolution (ha : a.Valid) (hf : Major a f d) (hg : Major a g d) :
    Major a (fun s => conv (f s) (g s)) d := by
  have hp (j : ℤ) := pow_nonneg (wt_pos j).le d
  have h1 := fun s (hs : s ∈ a.window) => hf.summable hs
  have h2 := fun s (hs : s ∈ a.window) => hg.summable hs
  obtain ⟨m,hm,hb⟩ := hf
  obtain ⟨n,hn,hc⟩ := hg
  have hm0 : 0 ≤ m := fun j => (mul_nonneg (hp j) (norm_nonneg _)).trans (hb j _ ha.start_mem)
  have hn0 : 0 ≤ n := fun j => (mul_nonneg (hp j) (norm_nonneg _)).trans (hc j _ ha.start_mem)
  refine ⟨_,(major_sum hm hn hm0 hn0).summable,fun j s hs => ?_⟩
  exact conv_major (h1 s hs) (h2 s hs) hm hn hp
    (fun i j => (pow_le_pow_left₀ (wt_pos _).le (wt_mul i j) d).trans_eq (mul_pow _ _ _))
    (fun i => hb i s hs) (fun i => hc i s hs) j

lemma Major.congr (hf : Major a f d) (h : EqOn f g a.window) : Major a g d := by
  obtain ⟨m,hm,hb⟩ := hf
  exact ⟨m,hm,fun j s hs => by rw [← h hs]; exact hb j s hs⟩

lemma Regular.product (ha : a.Valid) (hu : Regular a u d) (hv : Regular a v d) :
    Regular a (fun s => u s*v s) d := by
  apply (Major.convolution ha hu hv).congr
  exact fun _ hs => (coeff_mul (Major.summable hu hs) (Major.summable hv hs)).symm

lemma Regular.star (hu : Regular a u d) : Regular a (fun s => star (u s)) d := by
  obtain ⟨m,hm,hb⟩ := hu
  refine ⟨_,hm.comp_injective (neg_injective (G := ℤ)),fun j s hs => ?_⟩
  change wt j^d * ‖fourierCoeff (Star.star (u s)) j‖ ≤ m (-j)
  rw [coeff_star (u s) j,RCLike.norm_conj]
  simpa [coeffs,wt] using hb (-j) s hs

lemma Regular.cubic (ha : a.Valid) (hu : Regular a u d) :
    Regular a (fun s => cubicProfile (u s)) d := by
  simp_rw [cubic_eq]
  exact (hu.product ha hu.star).product ha hu


lemma Major.grad (hf : Major a f (d+1)) :
    Major a (fun s => DelayedHopf.grad (f s)) d := by
  obtain ⟨m,hm,hb⟩ := hf
  refine ⟨m,hm,fun j s hs => ?_⟩
  refine le_trans ?_ (hb j s hs)
  rw [grad_norm,pow_succ,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left zero_le_one) (pow_nonneg (wt_pos _).le _)) (norm_nonneg _)

lemma Major.derive (hf : Major a f (d+2)) :
    Major a (fun s j => (j:ℂ)^2 * f s j) d := by
  have he := hf.grad.grad
  obtain ⟨m,hm,hb⟩ := he
  refine ⟨m,hm,fun j s hs => ?_⟩
  simpa only [grad_two,neg_mul,norm_neg] using hb j s hs

lemma Major.tsum_cont (hf : Major a f d)
    (hc : ∀ j, ContinuousOn (fun s => f s j) a.window) :
    ContinuousOn (fun s => synth (f s)) a.window := by
  obtain ⟨m,hm,hb⟩ := hf.mono (Nat.zero_le d)
  exact synth_cont hc hm (fun j s hs => by simpa only [pow_zero,one_mul] using hb j s hs)

lemma source (ha : a.Valid) (d : ℕ) :
    Major a (fun _ j => (fhat a j : ℂ)) d := by
  refine ⟨_,((source_summable ha).add (source_moment ha d)).mul_left (2^d),
    fun j _ _ => ?_⟩
  rw [Complex.norm_real,Real.norm_of_nonneg (ha.fhat_pos j).le]
  change _ ≤ 2^d * (fhat a j + |(j:ℝ)|^d * fhat a j)
  have hf := ha.fhat_pos j
  have hj : wt j ≤ 2 * max 1 |(j:ℝ)| := by
    unfold wt
    linarith [le_max_left (1:ℝ) |(j:ℝ)|,le_max_right (1:ℝ) |(j:ℝ)|]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (wt_pos _).le hj d) hf.le).trans ?_
  rw [mul_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total 1 |(j:ℝ)| with h|h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left hf.le
  rw [max_eq_left h,one_pow,one_mul]
  exact le_add_of_nonneg_right (by positivity)

end Wiener
end DelayedHopf
