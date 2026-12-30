module

public import HopfSolutions.Proof.SpectralEnds

/-! Recover the frozen double series norm at any smaller radius, with no harmonic truncation. -/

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
variable {χ χ₀ : ℝ} {U V : ℂ → Jet} {i₀ : Channel} {x y : ℝ}

variable {J H : Jet}

lemma Estimate.reduce (hf : Estimate s f A) (ht : t ≤ s) : Estimate t f A :=
  hf.mono fun _ => mul_le_mul_of_nonneg_left ht (norm_nonneg _)

lemma Estimate.mult (hf : Estimate s f A) (hs : 0 ≤ s) (hB : 0 ≤ B)
    (hw : ∀ n, ‖g n‖ ≤ B*‖f n‖) : Estimate s g (B*A) := by
  intro T
  apply le_trans _ (mul_le_mul_of_nonneg_left (hf T) hB)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun n _ => (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hw n) (freq_pos n).le) hs).trans_eq (by ring)

lemma jet_nonneg (hr : 0 ≤ r) (m : ℕ) (J : Jet) (n : ℤ) : 0 ≤ jetMass m r J n := by
  unfold jetMass; positivity

lemma from_finite (hr : 0 ≤ r) (hj : Short m J)
    (h : ∀ S : Finset ℤ, ∑ n ∈ S, jetMass m r J n ≤ A) : JetBound m r A J :=
  ⟨short_iff.mp hj,summable_of_sum_le (jet_nonneg hr m J) h,
    Real.tsum_le_of_sum_le (jet_nonneg hr m J) h⟩

lemma finite_of (hr : 0 ≤ r) (hj : JetBound m r A J) (S : Finset ℤ) :
    ∑ n ∈ S, jetMass m r J n ≤ A :=
  (hj.2.1.sum_le_tsum S (fun n _ => jet_nonneg hr _ _ n)).trans hj.2.2

lemma jet_le (hj : JetBound m r A J) (hh : A ≤ B) : JetBound m r B J :=
  ⟨hj.1,hj.2.1,hj.2.2.trans hh⟩

lemma combine (hr : 0 ≤ r) (hj : Short m J) {W : Channel → ℕ → ℝ}
    (h : ∀ i d, d ≤ m → Estimate (r^d) (line J i d) (W i d)) :
    JetBound m r (∑ d ∈ Finset.range (m+1), (W .direct d + W .reflected d)) J := by
  apply from_finite hr hj
  intro S
  simp only [jetMass,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro d hd
  have hd' := Nat.le_of_lt_succ (Finset.mem_range.mp hd)
  apply le_trans _ (add_le_add (h .direct d hd' S) (h .reflected d hd' S))
  rw [← Finset.sum_add_distrib]
  exact le_of_eq (Finset.sum_congr rfl fun n _ => by unfold line freq; ring)

lemma halve_radius (hr : 0 ≤ r) (hs : r ≤ s/2) (hj : Short m J)
    (h : ∀ i d, d ≤ m → Estimate (s^d) (line J i d) A) : JetBound m r (4*A) J := by
  have ha := (h .direct 0 (Nat.zero_le _)).nonneg
  have hu : 0 ≤ s := by linarith
  apply jet_le (combine (W := fun _ d => A*(1/2)^d) hr hj (fun i d hd =>
    ((h i d hd).scale (show 0 ≤ (1/2:ℝ)^d by positivity)).reduce (by
      rw [← mul_pow]; exact pow_le_pow_left₀ hr (by linarith) _)))
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  have hv := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).summable.sum_le_tsum (Finset.range (m+1)) (fun _ _ => by positivity)
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hv
  linarith only [mul_le_mul_of_nonneg_left hv ha]

end Spectral
end DelayedHopf
