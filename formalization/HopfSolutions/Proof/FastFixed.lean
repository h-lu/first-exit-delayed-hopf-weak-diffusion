module

public import HopfSolutions.Proof.FastIterate

/-! Existence in a small ball and uniqueness for every ball satisfying the contraction estimate. -/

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

lemma vanish (hr : 0 < r) (h : ∀ j, Close m r T (speed A j) U V) :
    EqOn U V (Icc 0 T) := by
  intro t ht
  funext i n d
  have hh : Tendsto (fun j => speed A j / r^d) atTop (𝓝 0) := by
    simpa [speed] using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) one_half_lt_one).const_mul (A+A)).div_const (r^d)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (ge_of_tendsto hh
    (Eventually.of_forall fun j => (h j t ht).point hr i n d)) (norm_nonneg _)))

lemma Conditions.unique (h : Conditions F m r T K C M H) (hs : Shrinks T K C M A)
    (hu : Path (Icc 0 T) m r A U) (hv : Path (Icc 0 T) m r A V)
    (he : F.Solves m T P U) (hf : F.Solves m T P V) : EqOn U V (Icc 0 T) := by
  apply vanish (A := A) (m := m) h.radius
  intro j
  induction j with
  | zero => simpa [speed] using hu.close h.radius.le hv
  | succ j ih =>
    intro t ht
    rw [h.fixed hu he ht,h.fixed hv hf ht,speed_succ]
    exact h.step_close hu hv ih hs P t ht

lemma Small.fixed_point (h : Small F m r T K C M H A P) :
    EqOn (F.solution m T P) (F.step m T P (F.solution m T P)) (Icc 0 T) := by
  apply vanish (A := A) (m := m) h.radius
  intro j t ht
  have h₁ := (h.remainder (j+1) t ht).neg
  have h₂ := h.step_close (h.iter j) h.path (h.remainder j) h.half P t ht
  rw [← System.succ] at h₂
  have hh := h₁.add h.radius.le h₂
  rw [neg_sub,sub_add_sub_cancel,speed_succ,add_halves] at hh
  exact hh

theorem Small.solves (h : Small F m r T K C M H A P) :
    F.Solves m T P (F.solution m T P) := by
  intro i n d hd
  have he := evolution h.time (System.load_cont h.cont h.radius h.path) m F.heat P i n d hd
  have hv (t) (ht : t ∈ Icc 0 T) := congrFun (congrFun (congrFun (h.fixed_point ht) i) n) d
  refine ⟨(hv _ (start_mem h.time n)).trans he.1,fun t ht => ?_⟩
  rw [hv t ht]
  exact (he.2 t ht).congr hv (hv t ht)

end Fast
end DelayedHopf
