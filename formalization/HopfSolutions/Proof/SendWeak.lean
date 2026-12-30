module

public import HopfSolutions.Proof.SendTrace

/-! Uniform first moments suffice for continuity of the full cubic on an arbitrary transport. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Emission

open Passage Tracks Spectral Carrier Scaled
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N D : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ} {n : ℤ}
variable {J : Jet} {G G' : Trace} {U V : ℂ → Jet} {S : Set ℂ} {u₀ : Trajectory}
variable {f g : ℤ → ℂ} {P Q : Modes} {o : Sample} {seq : ℕ → Sample} {Y : Inner}

structure WeakOn (S : Set ℂ) (U : ℂ → Jet) (K : ℝ) : Prop where
  cont : ∀ i n d, ContinuousOn (fun z => U z i n d) S
  bound : ∀ z ∈ S, Weak (U z) K

lemma row_bound (h : Weak J K) (i : Channel) (d : ℕ) : Estimate 1 (line J i d) K := by
  obtain ⟨p,hp,he,hb⟩ := h
  exact Estimate.bound hp he zero_le_one (fun n => by rw [mul_one]; exact hb i n d)

lemma triple_cont {l₁ l₂ l₃ : ℂ → Modes}
    (hp : ContinuousOn l₁ S) (hq : ContinuousOn l₂ S) (hr : ContinuousOn l₃ S) (n : ℤ) :
    ContinuousOn (fun z => conv (conv (l₁ z) (l₂ z)) (l₃ z) n) S := by
  change ContinuousOn (fun z => Arc.atMode n (Arc.mul (Arc.mul (l₁ z) (l₂ z)) (l₃ z))) S
  fun_prop

namespace WeakOn
variable (h : WeakOn S U K)
include h

lemma row (i : Channel) (d : ℕ) :
    ContinuousOn (fun z => vector (line (U z) i d)) S := by
  intro z hz
  have := nhdsWithin_neBot_of_mem hz
  exact converge (l₀ := fun t => line (U t) i d)
    (Eventually.mono self_mem_nhdsWithin fun _ ht => row_bound (h.bound _ ht) i d)
    (fun n => h.cont i n d z hz)

lemma cubic_cont (i : Channel) (n : ℤ) (d : ℕ) :
    ContinuousOn (fun z => cubic (U z) i n d) S := by
  unfold cubic
  refine continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun k _ => ?_
  apply (triple_cont (h.row i j) (h.row i k) (h.row i.other (d-j-k)) n).congr
  intro z hz
  have he (i d) := vector_eq ((row_bound (h.bound z hz) i d).summed zero_lt_one)
  simp only [he]
  rfl

lemma load (b₀ : Coeff) (i : Channel) (n : ℤ) (d : ℕ) :
    ContinuousOn (fun z => b₀.load z (U z) i n d) S := by
  by_cases hd : d ≤ b₀.m
  · simp only [Coeff.load,truncate,ite_eq_left hd]
    exact ((((ContinuousOn.mul (by unfold Coeff.diag; fun_prop) (h.cont i n d)).add
      (continuousOn_const.mul (h.cont i n (d+1)))).add
      (continuousOn_const.mul (h.cont i n (d+2)))).add
      (continuousOn_const.mul (h.cubic_cont i n d))).add continuousOn_const
  simp only [Coeff.load,truncate,ite_eq_right hd]
  exact continuousOn_const
end WeakOn

end Emission
end DelayedHopf
