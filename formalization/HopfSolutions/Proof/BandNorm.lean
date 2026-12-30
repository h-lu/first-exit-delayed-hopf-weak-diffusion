module

public import HopfSolutions.Proof.BandExist
public import HopfSolutions.Proof.FastParity
public import HopfSolutions.Proof.ShiftGain

/-! Finite sums of the joint jet mass and their relation with the uniform polynomial bounds. -/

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

def total (S : Finset ℤ) (m : ℕ) (r : ℝ) (P : Jet) := ∑ n ∈ S, jetMass m r P n
def high (S : Finset ℤ) (m : ℕ) (r : ℝ) (P : Jet) := total (S.erase 0) m r P
def low (P : Jet) : Jet := fun i n => if n = 0 then P i n else 0
def oscillatory (P : Jet) := P - low P

lemma total_nn (hr : 0 ≤ r) (S m P) : 0 ≤ total S m r P :=
  Finset.sum_nonneg fun _ _ => jet_nonneg hr _ _ _

lemma total_le (hr : 0 ≤ r) {S' : Finset ℤ} (hs : S ⊆ S') (m P) :
    total S m r P ≤ total S' m r P :=
  Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => jet_nonneg hr _ _ _

lemma high_le (hr : 0 ≤ r) (S m P) : high S m r P ≤ total S m r P :=
  total_le hr (Finset.erase_subset ..) _ _

lemma total_bound (h : Control m r freq P A) (S) : total S m r P ≤ 2*A := by
  simp only [total,jet_eq,Finset.sum_add_distrib,two_mul]
  exact add_le_add (h .direct S) (h .reflected S)

lemma total_add (hr : 0 ≤ r) (S m P Q) :
    total S m r (P+Q) ≤ total S m r P + total S m r Q := by
  simp only [total,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n _
  rw [jet_eq,jet_eq,jet_eq,add_add_add_comm (freq n * pnorm m r (P .direct n)),
    ← mul_add _ (pnorm m r (P .direct n)),← mul_add _ (pnorm m r (P .reflected n))]
  exact add_le_add (mul_le_mul_of_nonneg_left (pnorm_add hr ..) (freq_pos n).le)
    (mul_le_mul_of_nonneg_left (pnorm_add hr ..) (freq_pos n).le)

@[simp] lemma total_neg (S m r P) : total S m r (-P) = total S m r P := by
  simp [total,jetMass]

lemma total_sub (hr : 0 ≤ r) (S m P Q) :
    total S m r (P-Q) ≤ total S m r P + total S m r Q := by
  simpa only [sub_eq_add_neg,total_neg] using total_add hr S m P (-Q)

lemma total_congr (hh : ∀ i n, n ∈ S → ∀ d, d ≤ m → P i n d = Q i n d) (r) :
    total S m r P = total S m r Q := by
  refine Finset.sum_congr rfl fun n hn => ?_
  unfold jetMass
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun d hd => by
    simp only [hh _ _ hn _ (Nat.le_of_lt_succ (Finset.mem_range.mp hd))])

lemma total_cont (hc : ∀ i n d, ContinuousOn (fun s => U s i n d) I) (S m r) :
    ContinuousOn (fun t => total S m r (U t)) I := by
  unfold total
  simp only [jet_eq]
  exact continuousOn_finsetSum _ fun n _ =>
    (continuousOn_const.mul (pnorm_cont _ continuousOn_const fun d _ => hc _ n d)).add
      (continuousOn_const.mul (pnorm_cont _ continuousOn_const fun d _ => hc _ n d))

end Band
end DelayedHopf
