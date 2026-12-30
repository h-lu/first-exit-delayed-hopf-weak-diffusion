module

public import HopfSolutions.Proof.SpectralCarry

/-! Cauchy products of angular sequences, with the ordering of the frozen cubic. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Spectral

open Tracks Cells Wiener

variable {a : Data} {η r s t b A B C D R L : ℝ} {f g u v : ℤ → ℂ} {p q : ℤ → ℝ}
variable {X : Space} {i j n : ℤ} {m k d : ℕ} {w z : ℂ} {F : Trace}

variable {U V W : ℕ → ℤ → ℂ}

def triple (U V W : ℕ → ℤ → ℂ) (d : ℕ) :=
  ∑ j ∈ Finset.range (d+1), ∑ k ∈ Finset.range (d-j+1),
    conv (conv (U j) (V k)) (W (d-j-k))

lemma conv_assoc (hf : Summable f) (hg : Summable g) (hu : Summable u) :
    conv (conv f g) u = conv f (conv g u) :=
  congrArg (fun v : Modes => (v : ℤ → ℂ))
    (Arc.mul_assoc' (Arc.pack hf) (Arc.pack hg) (Arc.pack hu))

lemma conv_sum {ι : Type*} {v : ι → ℤ → ℂ} (hf : Summable f) (S : Finset ι)
    (h : ∀ j ∈ S, Summable (v j)) :
    conv f (∑ j ∈ S, v j) = ∑ j ∈ S, conv f (v j) := by
  induction S using Finset.induction_on with
  | empty =>
    ext n
    simp [conv_fiber]
  | @insert j S hj ih =>
    have ht : ∀ i ∈ S, Summable (v i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hm : Summable (∑ i ∈ S, v i) := by
      simpa only [← Finset.sum_apply] using summable_sum ht
    rw [Finset.sum_insert hj,Finset.sum_insert hj,← ih ht]
    exact congrArg (fun v : Modes => (v : ℤ → ℂ))
      (map_add (Arc.mul (Arc.pack hf)) (Arc.pack (h j (Finset.mem_insert_self ..))) (Arc.pack hm))

lemma product_summed (hu : ∀ d, Summable (U d)) (hv : ∀ d, Summable (V d)) (d : ℕ) :
    Summable (product U V d) := by
  simpa only [product,← Finset.sum_apply] using
    summable_sum (s := Finset.range (d+1))
      (fun j _ => conv_summable (hu j) (hv (d-j)))

lemma triple_eq (hu : ∀ d, Summable (U d)) (hv : ∀ d, Summable (V d))
    (hw : ∀ d, Summable (W d)) (d : ℕ) :
    triple U V W d = product U (product V W) d := by
  unfold triple product
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [conv_sum (hu j) _ (fun k _ => conv_summable (hv k) (hw _))]
  exact Finset.sum_congr rfl fun k _ => conv_assoc (hu j) (hv k) (hw _)

lemma product_diff (hu : ∀ d, Summable (U d)) (hv : ∀ d, Summable (V d))
    (hw : ∀ d, Summable (W d)) (d : ℕ) :
    product U V d - product U W d = product U (V-W) d := by
  unfold product
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => (conv_sub2 (hu j) (hv _) (hw _)).symm

lemma product_est (hs : 0 < s) (hu : ∀ d, Estimate (s^d) (U d) A)
    (hv : ∀ d, Estimate (s^d) (V d) B) (d : ℕ) :
    Estimate (s^d) (product U V d) (((d:ℝ)+1)*(A*B)) := by
  unfold product
  rw [show ((d:ℝ)+1)*(A*B) = ∑ _j ∈ Finset.range (d+1), A*B by simp]
  apply Estimate.finset _ (pow_pos hs _).le
  intro j hj
  have he := (hu j).conv (hv (d-j)) (pow_pos hs _) (pow_pos hs _)
  rwa [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj))] at he

lemma halve (ha : 0 ≤ A)
    (hf : Estimate (s^d) f (((d:ℝ)+1)*A)) :
    Estimate ((s/2)^d) f A := by
  rw [div_pow,div_eq_mul_one_div]
  apply (hf.scale (by positivity)).le
  rw [← div_eq_mul_one_div,div_le_iff₀ (by positivity),mul_comm]
  have he : (d:ℝ)+1 ≤ 2^d := by exact_mod_cast Nat.lt_two_pow_self (n := d)
  gcongr


lemma lift_sum (hn : 0 < N a η) (hf : Summable f) (X : Space) (d : ℕ) :
    Summable (lift a η X f d) := by
  obtain ⟨u,_,hu⟩ := pieceMode hn hf X d
  rw [← hu]
  exact Arc.summed u

def cubicConst (A r : ℝ) :=
  A*(A*A*Cells.alg)*carryConst r + (A*momentSum r)*(A*A*carryConst r)

theorem triple_error (hf : Envelope a η r A f) (hg : Envelope a η r A g)
    (hn : 0 < N a η) (hr : 0 < r) (X : Space) (d : ℕ) :
    Estimate ((r/8)^d) (lift a η X (conv (conv f g) f) d -
      triple (lift a η X f) (lift a η X f) (lift a η X g) d)
      (cubicConst A r * leak a η r) := by
  let U := lift a η X f
  let V := lift a η X g
  let W := lift a η X (conv f g)
  have hu := lift_sum hn (hf.summed hn hr) X
  have hv := lift_sum hn (hg.summed hn hr) X
  have hp := hf.conv hg hn hr
  have hw := lift_sum hn (hp.summed hn hr) X
  have hs : 0 < r/4 := by positivity
  have h₁ := alias_error hf hp hn hr (s := r/8) (by constructor <;> linarith) X d
  have h₂ := alias_error hf hg hn hr (s := r/4) ⟨hs.le,le_rfl⟩ X
  have h₃ := hf.lift hn hr (s := r/4) ⟨hs.le,by linarith⟩ X
  have h₄ := product_est (U := U) (V := W - product U V) hs h₃ h₂ d
  have h₅ := halve (mul_nonneg (h₃ 0).nonneg (h₂ 0).nonneg) h₄
  rw [show r/4/2 = r/8 by ring,← product_diff hu hw (product_summed hu hv)] at h₅
  rw [show conv (conv f g) f = conv f (conv f g) from DiscreteConvolution.addRingConvolution_comm ..,triple_eq hu hu hv,
    ← sub_add_sub_cancel _ (product U W d)]
  exact (h₁.add h₅ (by positivity)).le (le_of_eq (by unfold cubicConst; ring))

end Spectral
end DelayedHopf
