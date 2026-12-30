module

public import HopfSolutions.Proof.TransferLower

/-! First angular moments of truncated jets for the mixed boundary problem. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Fast

open Tracks Passage Spectral
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ x y s t T A M D : ℝ}
variable {z c : ℂ} {I : Set ℝ} {i : Channel} {X : Space} {m d : ℕ} {n : ℤ}
variable {J P Q : Jet} {U V W : ℝ → Jet} {p q : ℤ → ℝ}

structure Budget (m : ℕ) (r A : ℝ) (P : Jet) : Prop where
  cut : ∀ i n d, m < d → P i n d = 0
  bound : Control m r freq P A

lemma budget_of (hr : 0 ≤ r) (hp : JetBound m r A P) : Budget m r A P := by
  refine ⟨fun i n d hd => ?_, control hr hp⟩
  rw [← hp.1]
  simp [truncate,not_le.mpr hd]

namespace Budget
variable (hp : Budget m r A P)
include hp

lemma nn : 0 ≤ A := (hp.bound .direct).nn

lemma le (h : A ≤ B) : Budget m r B P :=
  ⟨hp.cut, fun i => (hp.bound i).le h⟩

lemma finite (S : Finset ℤ) : ∑ n ∈ S, jetMass m r P n ≤ 2*A := by
  simp_rw [jet_eq,Finset.sum_add_distrib,two_mul]
  exact add_le_add (hp.bound .direct S) (hp.bound .reflected S)

lemma jetBound (hr : 0 ≤ r) : JetBound m r (2*A) P := by
  have hs : Summable (jetMass m r P) := by
    refine summable_of_sum_le (fun n => ?_) (hp.finite)
    rw [jet_eq]
    exact add_nonneg (mul_nonneg (freq_pos _).le (pnorm_nn hr _ _))
      (mul_nonneg (freq_pos _).le (pnorm_nn hr _ _))
  refine ⟨?_,hs,hasSum_le_of_sum_le hs.hasSum (hp.finite)⟩
  funext i n d
  by_cases h : d ≤ m
  · simp [truncate,h]
  simp [truncate,h,hp.cut i n d (not_le.mp h)]

lemma lines (hr : 0 < r) : Lines P := by
  intro i d
  by_cases hd : d ≤ m
  · exact (hp.bound i).summed hr freq_one hd
  rw [show line P i d = 0 by funext n; exact hp.cut i n d (not_le.mp hd)]
  exact summable_zero

lemma mode (i n) : freq n * pnorm m r (P i n) ≤ A := by
  simpa only [Finset.sum_singleton,line] using hp.bound i {n}

lemma point (hr : 0 < r) (i n d) : ‖P i n d‖ ≤ A / r^d := by
  rw [le_div_iff₀ (pow_pos hr _)]
  by_cases h : d ≤ m
  · exact (pnorm_point hr.le h _).trans
      ((le_mul_of_one_le_left (pnorm_nn hr.le _ _) (freq_one n)).trans (hp.mode i n))
  simpa [hp.cut i n d (not_le.mp h)] using hp.nn

lemma add (hr : 0 ≤ r) (hq : Budget m r B Q) : Budget m r (A+B) (P+Q) := by
  refine ⟨fun i n d hd => ?_,fun i => (hp.bound i).add (hq.bound i) hr freq_one⟩
  simp [hp.cut i n d hd,hq.cut i n d hd]

lemma neg : Budget m r A (-P) := by
  refine ⟨fun i n d hd => by simp [hp.cut i n d hd],fun i S => ?_⟩
  simpa [line,pnorm] using hp.bound i S

lemma sub (hr : 0 ≤ r) (hq : Budget m r B Q) : Budget m r (A+B) (P-Q) := by
  rw [sub_eq_add_neg]
  exact hp.add hr hq.neg

end Budget

lemma budget_zero (m r) : Budget m r 0 0 := by
  refine ⟨by simp,fun i S => ?_⟩
  simp [line,pnorm]

end Fast
end DelayedHopf
