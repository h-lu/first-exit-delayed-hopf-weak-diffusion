module

public import HopfSolutions.Proof.FastSeed

/-! An invariant even bound for all Picard steps and the exact mixed solution. -/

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
variable {F : System}

variable {f : Channel → ℕ → ℂ}

def evenCost (a : Data) (D H : ℝ) := 2*(D+H/a.p)

lemma even_step (ha : a.Valid) (hh : Late.normal a η)
    (h : Small (coefficients a η χ z f) m r T K C M B A P)
    (hf : ∀ i, pnorm m r (f i) ≤ H) (hp : Budget m r (η^2*D) (evenPart P))
    (hu : Path (Icc 0 T) m r A U)
    (he : ∀ t ∈ Icc 0 T, Budget m r (η^2*evenCost a D H) (evenPart (U t))) (ht : t ∈ Icc 0 T) :
    Budget m r (η^2*evenCost a D H) (evenPart ((coefficients a η χ z f).step m T P U t)) := by
  have hc : Close m r T (η^2*evenCost a D H) U (fun s => oddPart (U s)) := by
    intro s hs
    simpa only [oddPart,sub_sub_cancel] using he s hs
  have hv := h.step_close hu (hu.odd h.radius.le) hc h.half P t ht
  have hj := (hv.even h.radius.le).add h.radius.le (seed_budget ha hh h.radius.le ht hf hp χ z U)
  rw [even_sub,sub_add_cancel] at hj
  exact hj.le (le_of_eq (by unfold evenCost; ring))

theorem even_bound (ha : a.Valid) (hh : Late.normal a η)
    (h : Small (coefficients a η χ z f) m r T K C M B A P)
    (hf : ∀ i, pnorm m r (f i) ≤ H) (hp : Budget m r (η^2*D) (evenPart P))
    (ht : t ∈ Icc 0 T) :
    Budget m r (η^2*evenCost a D H)
      (evenPart ((coefficients a η χ z f).solution m T P t)) := by
  let G := coefficients a η χ z f
  have hi (k : ℕ) (s) (hs : s ∈ Icc 0 T) :
      Budget m r (η^2*evenCost a D H) (evenPart (G.iter m T P k s)) := by
    induction k generalizing s with
    | zero =>
      have he : evenPart (G.iter m T P 0 s) = 0 := by
        change evenPart 0 = 0
        funext i n d; simp [evenPart]
      rw [he]
      apply (budget_zero m r).le
      have h₁ := (pnorm_nn h.radius.le _ _).trans (hf .direct)
      unfold evenCost
      linarith only [hp.nn,mul_nonneg (sq_nonneg η) (div_nonneg h₁ ha.p_pos.le)]
    | succ k ih =>
      rw [System.succ]
      exact even_step ha hh h hf hp (h.iter k) ih hs
  refine budget_limit (l := atTop) (w := fun k => evenPart (G.iter m T P k t))
    (Eventually.of_forall fun k => hi k t ht) ?_
  intro i n d
  by_cases hn : Even n
  · simp only [evenPart,ite_eq_left hn]
    exact (h.uniform i n d).tendsto_at ht
  simp only [evenPart,ite_eq_right hn]
  exact tendsto_const_nhds

end Fast
end DelayedHopf
