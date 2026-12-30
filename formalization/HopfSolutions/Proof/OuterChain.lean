module

public import HopfSolutions.Proof.FieldInside

/-! Finite chains of the existing local Picard integrals. The logarithmic increment needs no division by an incoming mode. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Outer

open DiskFlow Slit Carrier Taylor

variable {a : Data} {η χ χ₀ r R K B C D T δ ε s : ℝ} {t z w v : ℂ}
variable {i : Channel} {j : Side} {X : Space} {A : Waves} {W : Space → Factors}
variable {u b : State} {n k : ℕ}

def input (u : State) (v : ℂ) (k : ℕ) : State :=
  Nat.rec (motive := fun _ => State) u
    (fun _ prev i => prev i * Complex.exp (2*integral prev v i)) k

lemma input_zero (u : State) (v : ℂ) : input u v 0 = u := rfl

lemma input_succ (u : State) (v : ℂ) (k : ℕ) :
    input u v (k+1) = fun i => input u v k i * Complex.exp (2*integral (input u v k) v i) := rfl

def sum (u : State) (v : ℂ) (k : ℕ) : State :=
  ∑ l ∈ Finset.range k, fun i => integral (input u v l) v i

def Good (u : State) (v : ℂ) (D : ℝ) (k : ℕ) : Prop :=
  ∀ l < k, (‖v‖+D)*height (input u v l) < 1

lemma Good.short (h : Good u v D k) (hn : n ≤ k) : Good u v D n :=
  fun l hl => h l (hl.trans_le hn)

lemma Good.safe (h : Good u v D k) (hn : n < k) (hv : ‖v‖ ≤ B) :
    Safe B D (input u v n) v := ⟨hv,h _ hn⟩

lemma cont_sum {E : Type*} [TopologicalSpace E] {S : Set E}
    {p : E → State} {q : E → ℂ} (hp : ContinuousOn p S) (hq : ContinuousOn q S)
    (hD : 0 < D) (hb : ∀ x ∈ S, ‖q x‖ ≤ B) (hg : ∀ x ∈ S, Good (p x) (q x) D k) :
    ContinuousOn (fun x => input (p x) (q x) k) S ∧
    ContinuousOn (fun x => sum (p x) (q x) k) S := by
  induction k with
  | zero => simp only [sum,Finset.range_zero,Finset.sum_empty,input_zero]; exact ⟨hp,continuousOn_const⟩
  | succ k ih =>
    obtain ⟨hi,hs⟩ := ih (fun x hx => (hg x hx).short k.le_succ)
    have hm i := continuous_integral hi hq hD
      (fun x hx => (hg x hx).safe k.lt_succ_self (hb x hx)) i
    constructor
    · simp only [input_succ]
      exact continuousOn_pi.mpr fun i => (continuousOn_pi.mp hi i).mul
        (continuousOn_const.mul (hm i)).cexp
    simp only [sum,Finset.sum_range_succ]
    exact hs.add (continuousOn_pi.mpr hm)

lemma Good.near {E : Type*} [TopologicalSpace E] {x : E}
    {p : E → State} {q : E → ℂ} (h : Good (p x) (q x) D k) (hD : 0 < D)
    (hp : Continuous p) (hq : Continuous q) :
    (∀ᶠ y in 𝓝 x, Good (p y) (q y) D k) ∧ ContinuousAt (fun y => sum (p y) (q y) k) x := by
  have hn : ∀ᶠ y in 𝓝 x, ‖q y‖ < ‖q x‖+1 :=
    hq.norm.continuousAt.eventually (gt_mem_nhds (by linarith))
  let S (l : ℕ) := {y | ‖q y‖ < ‖q x‖+1 ∧ Good (p y) (q y) D l}
  have hc (l : ℕ) := cont_sum (k := l) (S := S l) hp.continuousOn hq.continuousOn
    hD (B := ‖q x‖+1) (fun _ hh => hh.1.le) (fun _ hh => hh.2)
  have hl : S k ∈ 𝓝 x := by
    induction k with
    | zero => filter_upwards [hn] with y hy; exact ⟨hy,fun l hl => (Nat.not_lt_zero _ hl).elim⟩
    | succ k ih =>
      have hm := ih (h.short k.le_succ)
      have hh := (hq.norm.continuousAt.add (continuousAt_const (y := D))).mul
        (height_cont.continuousAt.comp ((hc k).1.continuousAt hm))
      filter_upwards [hm,hh.eventually (gt_mem_nhds (h k k.lt_succ_self))] with y hy h'
      refine ⟨hy.1,fun l hl => ?_⟩
      rcases (Nat.le_of_lt_succ hl).eq_or_lt with rfl|hl
      · exact h'
      exact hy.2 l hl
  exact ⟨Eventually.mono hl fun _ hy => hy.2,(hc k).2.continuousAt hl⟩


lemma approx_sum {S : Set ℂ} (hs : IsCompact S) {p : ℂ → State} {q : ℂ → ℂ}
    (hp : ∀ i, Approximable S fun z => p z i) (hq : Approximable S q)
    (hD : 0 < D) (hg : ∀ x ∈ S, Good (p x) (q x) D k) :
    (∀ i, Approximable S fun x => input (p x) (q x) k i) ∧
    (∀ i, Approximable S fun x => sum (p x) (q x) k i) := by
  obtain ⟨B,hb⟩ := hs.exists_bound_of_continuousOn hq.continuousOn
  induction k with
  | zero =>
    simp only [input_zero,sum,Finset.range_zero,Finset.sum_empty,Pi.zero_apply]
    exact ⟨hp,fun i => Approximable.const _⟩
  | succ k ih =>
    obtain ⟨hi,ht⟩ := ih (fun x hx => (hg x hx).short k.le_succ)
    have hm i := regular_integral hs hi hq hD
      (fun x hx => (hg x hx).safe k.lt_succ_self (hb x hx)) i
    constructor
    · intro i
      rw [show (fun x => input (p x) (q x) (k+1) i) =
        fun x => input (p x) (q x) k i * Complex.exp
          (2*integral (input (p x) (q x) k) (q x) i) by simp only [input_succ]]
      exact (hi i).mul (((Approximable.const _).mul (hm i) hs).post Complex.differentiable_exp hs) hs
    intro i
    simp only [sum,Finset.sum_range_succ,Pi.add_apply]
    exact (ht i).add (hm i)

end Outer
end DelayedHopf
