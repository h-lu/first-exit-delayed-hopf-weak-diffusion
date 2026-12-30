module

public import HopfSolutions.Proof.FastResponse

/-! Linear propagation with mixed data, including endpoint derivatives and subtraction. -/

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

variable {q₀ : Channel → ℤ → ℂ}

def Evolution (m : ℕ) (T : ℝ) (q₀ : Channel → ℤ → ℂ) (P : Jet)
    (U V : ℝ → Jet) :=
  ∀ i n d, d ≤ m →
    V (start T n) i n d = datum P i n d ∧
    ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => V s i n d)
      (-q₀ i n*V t i n d + U t i n d) (Icc 0 T) t

lemma propagated (hd : d ≤ m) (T q₀ P U i n) :
    (fun t => propagate m T q₀ P U t i n d) =
      solve (q₀ i n) (datum P i n d) (fun s => U s i n d) (start T n) := by
  funext t
  simp only [propagate,truncate,ite_eq_left hd,Pi.add_apply,homogeneous,response,solve]

lemma evolution (hT : 0 ≤ T) (hc : Coherent (Icc 0 T) U) (m q₀ P) :
    Evolution m T q₀ P U (propagate m T q₀ P U) := by
  intro i n d hd
  have he (s) := congrFun (propagated hd T q₀ P U i n) s
  refine ⟨by rw [he,solve_self],fun t ht => ?_⟩
  rw [propagated hd,he]
  exact solve_deriv (hc i n d) (start_mem hT n) ht _ _

lemma propagated_cont (hc : Coherent (Icc 0 T) U) (m q₀ P) :
    Coherent (Icc 0 T) (propagate m T q₀ P U) := by
  intro i n d t ht
  by_cases hd : d ≤ m
  · exact ((evolution (ht.1.trans ht.2) hc m q₀ P i n d hd).2 t ht).continuousWithinAt
  simp only [propagate,truncate,ite_eq_right hd]
  exact continuousWithinAt_const

lemma Evolution.fixed (he : Evolution m T q₀ P U V) (hc : Coherent (Icc 0 T) U)
    (hv : ∀ t ∈ Icc 0 T, Budget m r A (V t)) :
    EqOn V (propagate m T q₀ P U) (Icc 0 T) := by
  intro t ht
  funext i n d
  by_cases hd : d ≤ m
  · obtain ⟨h₁,h₂⟩ := he i n d hd
    have h := solve_eq (hc i n d) (start_mem (ht.1.trans ht.2) n)
      (g := fun s => V s i n d) h₂ ht
    rw [h₁] at h
    exact h.trans (congrFun (propagated hd T q₀ P U i n) t).symm
  simp [propagate,truncate,hd,(hv t ht).cut i n d (not_le.mp hd)]

lemma propagated_sub (hu : Coherent (Icc 0 T) U) (hv : Coherent (Icc 0 T) V)
    (ht : t ∈ Icc 0 T) (m q₀ P Q) :
    propagate m T q₀ P U t - propagate m T q₀ Q V t =
      propagate m T q₀ (P-Q) (U-V) t := by
  funext i n d
  by_cases hd : d ≤ m
  · have he (P U) := congrFun (propagated hd T q₀ P U i n) t
    simp only [Pi.sub_apply,he]
    rw [solve_sub (hu i n d) (hv i n d) (start_mem (ht.1.trans ht.2) n) ht]
    by_cases h : n = 0 <;> simp [datum,h] <;> rfl
  simp [propagate,truncate,hd]

end Fast
end DelayedHopf
