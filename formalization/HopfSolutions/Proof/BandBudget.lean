module

public import HopfSolutions.Proof.BandNorm

/-! Bounding arbitrary partial sums by the retained mass and the tail. -/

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

open Fast

lemma part_le (hr : 0 ≤ r) (P : Jet) (i n m) :
    freq n*pnorm m r (P i n) ≤ jetMass m r P n := by
  have hn (i) := mul_nonneg (freq_pos n).le (pnorm_nn hr m (P i n))
  rw [jet_eq]
  cases i
  · exact le_add_of_nonneg_right (hn _)
  · exact le_add_of_nonneg_left (hn _)

lemma part_sum (hr : 0 ≤ r) (P i m S) :
    (∑ n ∈ S, freq n*pnorm m r (P i n)) ≤ total S m r P :=
  Finset.sum_le_sum fun n _ => part_le hr P i n m

lemma part_point (hr : 0 ≤ r) (hn : n ∈ S) (P i m) :
    pnorm m r (P i n) ≤ total S m r P :=
  (le_mul_of_one_le_left (pnorm_nn hr m _) (freq_one n)).trans
    ((part_le hr P i n m).trans
      (Finset.single_le_sum (fun n _ => jet_nonneg hr m P n) hn))

def Tail (S : Finset ℤ) (m : ℕ) (r A : ℝ) (P : Jet) :=
  ∀ i (L : Finset ℤ), Disjoint L S → ∑ n ∈ L, freq n * pnorm m r (P i n) ≤ A

lemma bound_tail (hr : 0 ≤ r) (hp : Short m P) (ht : Tail S m r A P) :
    Budget m r (total S m r P + A) P := by
  refine ⟨hp,fun i F => ?_⟩
  rw [← Finset.sum_inter_add_sum_sdiff F S]
  exact add_le_add ((part_sum hr P i m _).trans (total_le hr Finset.inter_subset_right ..))
    (ht _ _ Finset.sdiff_disjoint)

lemma budget (hr : 0 ≤ r) (hp : Kept S m P) : Budget m r (total S m r P) P := by
  have ht : Tail S m r 0 P := by
    intro i L hd
    refine le_of_eq (Finset.sum_eq_zero fun n hn => ?_)
    simp [hp.2 i n (Finset.disjoint_left.mp hd hn),pnorm]
  simpa using bound_tail hr hp.1 ht

lemma budget_low (hr : 0 ≤ r) (hp : Budget m r A P) : Budget m r A (low P) :=
  hp.dominate hr fun i n d => by by_cases hn : n = 0 <;> simp [low,hn]

lemma budget_high (hr : 0 ≤ r) (hp : Kept S m P) :
    Budget m r (high S m r P) (P - low P) := by
  have hh : Kept (S.erase 0) m (P - low P) := by
    constructor
    · intro i n d hd
      by_cases hn : n = 0 <;> simp [low,hn,hp.1 i n d hd]
    intro i n hn
    by_cases h : n = 0
    · simp [low,h]
    simp [low,h,hp.2 i n (fun hh => hn (Finset.mem_erase.mpr ⟨h,hh⟩))]
  have he : total (S.erase 0) m r (P - low P) = high S m r P :=
    total_congr (fun i n hn d _ => by simp [low,(Finset.mem_erase.mp hn).1]) r
  rw [← he]
  exact budget hr hh

end Band
end DelayedHopf
