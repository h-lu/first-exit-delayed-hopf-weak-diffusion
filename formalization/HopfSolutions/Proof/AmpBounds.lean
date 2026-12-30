module

public import HopfSolutions.Proof.AmpFactor

/-! Uniform integration of the coupled bounds for the free component and the high modes. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Amplify

open Tracks Spectral Passage Growth
variable {a : Data} {b : Setup} {η χ χ₀ c h k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X : Space} {u : Trajectory} {i : Channel} {j n : ℤ} {d m : ℕ} {S : Finset ℤ}
variable {P Q J W : Jet} {U V : ℝ → Jet} {I : Set ℝ} {f g : ℕ → ℂ}

open Fast Band
variable {T₁ ε δ H L₀ A₀ B₀ K₀ : ℝ} {ζ : ℂ} {F : Fast.System}
variable {Y Z : ℝ → Jet} {q : ℝ → ℂ}

open Logistic
variable {e : ℝ} {E : ℝ → ℝ}
def lossBound (p K e T δ : ℝ) := (δ + K*e*T)*charge p K

lemma charge_pos (p K) : 0 < charge p K := Real.exp_pos _

namespace Interval
variable (h₀ : Interval p K e x T)
include h₀

lemma barrier_le (hd : 0 ≤ δ) (ht : t ∈ Icc 0 T) :
    barrier p K e x δ t ≤ lossBound p K e T δ * ray p x t := by
  have h₁ := h₀.ampl
  have h₂ := h₀.small.1
  have h₃ := h₀.time
  have h₄ := h₀.ray_pos t
  rw [barrier,lossBound,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht.2 (by positivity)))
    (h₀.bounded ht).2 (Real.exp_pos _).le (by positivity)) h₄.le

lemma error (hc : ContinuousOn E (Icc 0 T)) (hd : 0 ≤ δ) (hE : E 0 ≤ δ*x)
    (hl : lossBound p K e T δ < 1)
    (hh : ∀ t ∈ Icc 0 T, E t ≤ ray p x t → Support E (Icc 0 T) t
      ((p+rate p K e x t)*E t + K*e*ray p x t)) :
    ∀ t ∈ Icc 0 T, E t ≤ lossBound p K e T δ * ray p x t := by
  have ha := h₀.ampl
  have he := h₀.small.1
  have hx := h₀.start
  have hi : E 0 ≤ barrier p K e x δ 0 := by
    rw [barrier,show ray p x 0 = x by simp [ray],mul_zero,add_zero]
    exact hE.trans (le_mul_of_one_le_right (by positivity)
      (h₀.bounded (left_mem_Icc.mpr h₀.time)).1)
  have hw : ContinuousOn (ray p x) (Icc 0 T) :=
    fun s _ => (ray_deriv p x s).continuousAt.continuousWithinAt
  have hm := bootstrap h₀.time hc hw hi
    (α := fun t => p+rate p K e x t) (β := fun t => K*e*ray p x t)
    (K := p+2*K) (fun t ht => add_le_add le_rfl (h₀.price ht)) hh
    (fun t _ => barrier_deriv h₀.slope K e x δ t)
    (fun t ht => add_le_add le_rfl (le_mul_of_one_le_right
      (mul_nonneg (by positivity) (h₀.ray_pos t).le) (h₀.bounded ht).1))
    (fun t ht => (h₀.barrier_le hd ht).trans_lt
      (mul_lt_of_lt_one_left (h₀.ray_pos t) hl))
  exact fun t ht => (hm t ht).trans (h₀.barrier_le hd ht)

lemma modes (hc : ContinuousOn E (Icc 0 T)) (hB : 0 ≤ B) (hE : E 0 ≤ B)
    (hh : ∀ t ∈ Icc 0 T, Support E (Icc 0 T) t (rate p K e x t*E t)) :
    E T ≤ B*charge p K := by
  have hd (t) : HasDerivAt (fun s => B*factor p K e x s)
      (rate p K e x t*(B*factor p K e x t)) t := by
    rw [mul_left_comm]
    exact (factor_deriv h₀.slope K e x t).const_mul B
  have hi := hE.trans (le_mul_of_one_le_right hB (h₀.bounded (left_mem_Icc.mpr h₀.time)).1)
  have hm := comparison h₀.time hc (g₁ := fun s => B*factor p K e x s) hi (α := rate p K e x) (fun _ ht => h₀.price ht)
    (β := fun _ => 0) (fun t ht => by simpa using hh t ht)
    (fun t _ => hd t) (fun _ _ => by simp)
  exact hm.trans (mul_le_mul_of_nonneg_left (h₀.bounded (right_mem_Icc.mpr h₀.time)).2 hB)
end Interval

end Amplify
end DelayedHopf
