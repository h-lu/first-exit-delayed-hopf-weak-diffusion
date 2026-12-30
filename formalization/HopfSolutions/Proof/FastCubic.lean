module

public import HopfSolutions.Proof.FastBudget

/-! The cubic is locally Lipschitz with a constant independent of the Taylor degree. -/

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

lemma add_control (hr : 0 ≤ r) (hw : ∀ n, 1 ≤ p n)
    (hp : Control m r p P A) (hq : Control m r p Q B) :
    Control m r p (P+Q) (A+B) :=
  fun i => (hp i).add (hq i) hr hw

lemma scale_control (hp : Control m r p P A) (hc : 0 ≤ C) (hq : ∀ i n, q n * pnorm m r (Q i n) ≤
      C * (p n * pnorm m r (P i n))) :
    Control m r q Q (C*A) := by
  intro i S
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hp i S) hc)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun n _ => hq i n

lemma triple_est (hr : 0 < r) (hp : Budget m r A P) (hq : Budget m r B Q)
    (hj : Budget m r C J) : Control m r freq (Tracks.triple P Q J) (A*(B*C)) := by
  intro i
  rw [line_triple (hp.lines hr) (hq.lines hr) (hj.lines hr)]
  exact (hp.bound i).product ((hq.bound i).product (hj.bound i.other) hr freq_one freq_one
    freq_one freq_mul) hr freq_one freq_one freq_one freq_mul

lemma cubic_diff (hr : 0 < r) (hp : Budget m r A P) (hq : Budget m r A Q)
    (hd : Budget m r B (P-Q)) : Control m r freq (cubic P - cubic Q) (3*A^2*B) := by
  have he : cubic P - cubic Q =
      Tracks.triple (P-Q) P P + Tracks.triple Q (P-Q) P + Tracks.triple Q Q (P-Q) := by
    have hu := hp.lines hr
    have hv := hq.lines hr
    rw [Tracks.cubic_eq,Tracks.cubic_eq,triple_sub1 hv hu hu hu,triple_sub2 hv hv hu hu,
      triple_sub3 hv hv hv hu]
    abel
  rw [he]
  have hb := add_control hr.le freq_one (add_control hr.le freq_one (triple_est hr hd hp hp)
    (triple_est hr hq hd hp)) (triple_est hr hq hq hd)
  exact fun i => (hb i).le (le_of_eq (by ring))

lemma Budget.row (hp : Budget m r A P) (hr : 0 < r) (i d) :
    Estimate 1 (line P i d) (A / r^d) := by
  intro S
  rw [le_div_iff₀ (pow_pos hr _),Finset.sum_mul]
  by_cases hd : d ≤ m
  · apply le_trans _ (hp.bound i S)
    refine Finset.sum_le_sum fun n _ => ?_
    rw [mul_one,mul_assoc]
    exact mul_le_mul_of_nonneg_left (pnorm_point hr.le hd _) (freq_pos n).le
  rw [show line P i d = 0 by funext n; exact hp.cut i n d (not_le.mp hd)]
  simpa using hp.nn


structure Path (I : Set ℝ) (m : ℕ) (r A : ℝ) (U : ℝ → Jet) : Prop where
  cont : ∀ i n d, ContinuousOn (fun t => U t i n d) I
  budget : ∀ t ∈ I, Budget m r A (U t)

namespace Path
open Emission
variable (h : Path I m r A U)
include h
lemma row (hr : 0 < r) (i d) : ContinuousOn (fun t => vector (line (U t) i d)) I := by
  intro t ht
  have := nhdsWithin_neBot_of_mem ht
  exact converge (l₀ := fun s => line (U s) i d)
    (Eventually.mono self_mem_nhdsWithin fun _ hs => (h.budget _ hs).row hr i d)
    (fun n => h.cont i n d t ht)

lemma cubic_cont (hr : 0 < r) (i n d) : ContinuousOn (fun t => cubic (U t) i n d) I := by
  have hc {f g l : ℝ → Modes} (hf : ContinuousOn f I) (hg : ContinuousOn g I)
      (hl : ContinuousOn l I) :
      ContinuousOn (fun t => conv (conv (f t) (g t)) (l t) n) I := by
    change ContinuousOn (fun t => Arc.atMode n (Arc.mul (Arc.mul (f t) (g t)) (l t))) I
    fun_prop
  unfold cubic
  refine continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun k _ => ?_
  apply (hc (h.row hr i j) (h.row hr i k) (h.row hr i.other (d-j-k))).congr
  intro t ht
  have he (i d) := vector_eq ((h.budget t ht).lines hr i d)
  simp only [he]
  rfl

end Path

end Fast
end DelayedHopf
