module

public import HopfSolutions.Proof.BandTail
public import HopfSolutions.Proof.BandTangent

/-! Summing coefficient-wise supporting derivatives in the projected angular norm. -/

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

variable {Y : ℝ → Jet} {F : Jet} {q : Channel → ℤ → ℂ}
variable {α : ℤ → ℝ}

def Forced (S : Finset ℤ) (m : ℕ) (I : Set ℝ) (t : ℝ)
    (Y : ℝ → Jet) (q : Channel → ℤ → ℂ) (F : Jet) :=
  ∀ i n, n ∈ S → ∀ d, d ≤ m →
    HasDerivWithinAt (fun s => Y s i n d) (q i n*Y t i n d + F i n d) I t

lemma support_mode (hr : 0 < r) (ht : t ∈ I) (hd : Forced S m I t Y q F) (hn : n ∈ S)
    (hq : ∀ i, (q i n).re ≤ A) :
    Support (fun s => jetMass m r (Y s) n) I t
      (A * jetMass m r (Y t) n + jetMass m r F n) := by
  have hh (i) := (Shift.fixed_support (u := fun s => Y s i n) (z := q i n)
    (f := F i n) hr ht (hd i n hn)).const_mul (freq_pos n).le
  simp only [jet_eq]
  apply ((hh .direct).add (hh .reflected)).le
  have he (i) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (hq i) (pnorm_nn hr.le m (Y t i n))) (freq_pos n).le
  linarith only [he .direct,he .reflected]

lemma support (hr : 0 < r) (ht : t ∈ I) (hd : Forced S m I t Y q F)
    (hq : ∀ i n, n ∈ S → (q i n).re ≤ α n)
    (hf : ∀ n ∈ S, α n * jetMass m r (Y t) n + jetMass m r F n ≤
      A*jetMass m r (Y t) n + jetMass m r J n) :
    Support (fun s => total S m r (Y s)) I t (A*total S m r (Y t) + total S m r J) := by
  simp only [total,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Support.sum (u := fun n s => jetMass m r (Y s) n)
    (fun n hn => (support_mode hr ht hd hn (fun i => hq i n hn)).le (hf n hn))

lemma support_simple (hr : 0 < r) (ht : t ∈ I) (hd : Forced S m I t Y q F)
    (hf : ∀ i n, n ∈ S → (q i n).re * pnorm m r (Y t i n) + pnorm m r (F i n) ≤
      A*pnorm m r (Y t i n) + pnorm m r (J i n)) :
    Support (fun s => total S m r (Y s)) I t (A*total S m r (Y t) + total S m r J) := by
  simp only [total,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Support.sum (u := fun n s => jetMass m r (Y s) n)
  intro n hn
  have hh (i) := (Shift.fixed_support (u := fun s => Y s i n) (z := q i n)
    (f := F i n) hr ht (hd i n hn)).const_mul (freq_pos n).le
  simp only [jet_eq]
  apply ((hh .direct).add (hh .reflected)).le
  have he (i) := mul_le_mul_of_nonneg_left (hf i n hn) (freq_pos n).le
  linarith only [he .direct,he .reflected]

end Band
end DelayedHopf
