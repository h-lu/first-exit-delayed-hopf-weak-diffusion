module

public import HopfSolutions.Proof.BandBudget

/-! Uniform angular truncation from the propagated second moment of the mixed solution. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Band

open Tracks Spectral Passage Growth
variable {a : Data} {b : Setup} {η χ χ₀ c h k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X : Space} {u : Trajectory} {i : Channel} {j n : ℤ} {d m : ℕ} {S : Finset ℤ}
variable {P Q J W : Jet} {U V : ℝ → Jet} {I : Set ℝ} {f g : ℕ → ℂ}

open Cells

structure CoversRange (S : Finset ℤ) (R : ℝ) : Prop where
  symm : Symmetric S
  zero : 0 ∈ S
  outside : ∀ n, n ∉ S → R ≤ freq n

lemma cover_range (R : ℝ) : ∃ S, CoversRange S R := by
  obtain ⟨k,hk⟩ := exists_nat_gt R
  refine ⟨Emission.band k,?_,?_,?_⟩
  · intro n
    simp [Emission.band]
    omega
  · simp [Emission.band]
  intro n hn
  rw [Emission.band,Finset.mem_Icc] at hn
  have he : (k:ℤ) ≤ |n| := le_of_not_ge (fun h => hn (abs_le.mp h))
  exact hk.le.trans ((show (k:ℝ) ≤ |(n:ℝ)| by exact_mod_cast he).trans
    (le_add_of_nonneg_left zero_le_one))

lemma moment_tail (hr : 0 ≤ r) (hw : CoversRange S R) (hK : 0 ≤ K)
    (h : Shift.Moment m r T U 2 K) (ht : t ∈ Icc 0 T) (hR : 0 < R) :
    Tail S m r (K*totalMass/R) (U t) := by
  intro i L hd
  rw [le_div_iff₀ hR,Finset.sum_mul]
  have h₁ : ∑ n ∈ L, sqTail n ≤ totalMass :=
    sqTail_sum.sum_le_tsum L fun n _ => (sqTail_pos _).le
  apply le_trans _ (mul_le_mul_of_nonneg_left h₁ hK)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have h₂ := mul_le_mul_of_nonneg_left (hw.outside _ (Finset.disjoint_left.mp hd hn))
    (mul_nonneg (freq_pos n).le (pnorm_nn hr m (U t i n)))
  exact h₂.trans ((le_of_eq (by ring)).trans (h _ ht i n))

lemma cutoff (hr : 0 ≤ r) (hK : 0 ≤ K) (h : Shift.Moment m r T U 2 K)
    (R : ℝ) (hA : 0 < A) :
    ∃ S, CoversRange S R ∧ ∀ t ∈ Icc 0 T, Tail S m r A (U t) := by
  let B := max R (K*totalMass/A+1)
  have he := le_max_right R (K*totalMass/A+1)
  have ht : 0 ≤ totalMass := tsum_nonneg fun n => (sqTail_pos _).le
  have hb : 0 < B := lt_of_lt_of_le (by positivity) he
  obtain ⟨S,hS⟩ := cover_range B
  have h₁ : K*totalMass/B ≤ A := by
    rw [div_le_iff₀ hb,mul_comm A,← div_le_iff₀ hA]
    exact (le_add_of_nonneg_right zero_le_one).trans he
  exact ⟨S,⟨hS.symm,hS.zero,fun n hn => (le_max_left ..).trans (hS.outside n hn)⟩,
    fun t h' i L hd => (moment_tail hr hS hK h h' hb i L hd).trans h₁⟩

end Band
end DelayedHopf
