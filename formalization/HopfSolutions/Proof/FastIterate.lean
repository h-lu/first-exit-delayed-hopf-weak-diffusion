module

public import HopfSolutions.Proof.FastSmall

/-! Geometric convergence uniformly over the fast interval, with control of every finite partial sum. -/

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

lemma budget_limit {ι : Type*} {l : Filter ι} [l.NeBot] {w : ι → Jet}
    (hw : ∀ᶠ j in l, Budget m r A (w j))
    (ht : ∀ i n d, Tendsto (fun j => w j i n d) l (𝓝 (P i n d))) :
    Budget m r A P := by
  refine ⟨fun i n d hd => ?_,fun i S => ?_⟩
  · exact tendsto_nhds_unique (ht i n d) (tendsto_const_nhds.congr'
      (hw.mono fun j hj => (hj.cut i n d hd).symm))
  refine le_of_tendsto (tendsto_finsetSum S fun n _ =>
    (tendsto_finsetSum (Finset.range (m+1)) fun d _ =>
      (ht i n d).norm.mul_const (r^d)).const_mul (freq n)) ?_
  exact hw.mono fun j hj => hj.bound i S

namespace System

def iter (F : System) (m : ℕ) (T : ℝ) (P : Jet) (j : ℕ) :=
  (F.step m T P)^[j] 0

def solution (F : System) (m : ℕ) (T : ℝ) (P : Jet) : ℝ → Jet :=
  fun t i n d => limUnder atTop (fun j => F.iter m T P j t i n d)

lemma succ (F : System) (m T P j) :
    F.iter m T P (j+1) = F.step m T P (F.iter m T P j) := Function.iterate_succ_apply' ..

end System

def speed (A : ℝ) (j : ℕ) := (A+A)*(1/2:ℝ)^j

lemma speed_succ (A : ℝ) (j : ℕ) : speed A (j+1) = speed A j/2 := by
  rw [speed,speed,pow_succ]
  ring

namespace Small
variable (h : Small F m r T K C M H A P)
include h

lemma iter (j : ℕ) : Path (Icc 0 T) m r A (F.iter m T P j) := by
  induction j with
  | zero => exact ⟨fun _ _ _ => continuousOn_const,fun _ _ => (budget_zero m r).le h.nonneg⟩
  | succ j ih => rw [System.succ]; exact h.next ih

lemma tail (k j : ℕ) :
    Close m r T (speed A j) (F.iter m T P j) (F.iter m T P (k+j)) := by
  induction j with
  | zero =>
    rw [speed,pow_zero,mul_one]
    exact (h.iter 0).close h.radius.le (h.iter (k+0))
  | succ j ih =>
    rw [speed_succ,← add_assoc,System.succ,System.succ _ _ _ _ (k+j)]
    exact h.step_close (h.iter j) (h.iter (k+j)) ih h.half P

lemma uniform (i n d) :
    TendstoUniformlyOn (fun j t => F.iter m T P j t i n d)
      (fun t => F.solution m T P t i n d) atTop (Icc 0 T) := by
  apply Arc.geometric_limit (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (B := (A+A)/r^d)
  intro t ht j
  rw [dist_eq_norm]
  have hh := (h.tail 1 j t ht).point h.radius i n d
  rw [add_comm 1] at hh
  exact hh.trans_eq (by unfold speed; ring)

lemma path : Path (Icc 0 T) m r A (F.solution m T P) := by
  refine ⟨fun i n d => (h.uniform i n d).continuousOn
    (Frequently.of_forall fun j => (h.iter j).cont i n d),fun t ht => ?_⟩
  exact budget_limit (l := atTop) (w := fun j => F.iter m T P j t)
    (Eventually.of_forall fun j => (h.iter j).budget t ht)
    (fun i n d => (h.uniform i n d).tendsto_at ht)

lemma remainder (j : ℕ) : Close m r T (speed A j) (F.iter m T P j) (F.solution m T P) := by
  intro t ht
  refine budget_limit (l := atTop) (w := fun k => F.iter m T P j t - F.iter m T P (k+j) t)
    (Eventually.of_forall fun k => h.tail k j t ht) (fun i n d => ?_)
  exact tendsto_const_nhds.sub (((h.uniform i n d).tendsto_at ht).comp
    (tendsto_add_atTop_nat j))

end Small

end Fast
end DelayedHopf
