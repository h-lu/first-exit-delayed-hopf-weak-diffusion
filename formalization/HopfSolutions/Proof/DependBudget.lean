module

public import HopfSolutions.Proof.DependDual

/-! Cauchy estimates for each jet and its truncated angular moment. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Dependence

open Tracks Cells Passage Metric
variable {a : Data} {b : Setup} {x y s t r k c L M C D A B K R T η χ : ℝ}
variable {z w ξ : ℂ} {i : Channel} {n : ℤ} {d m : ℕ} {u v : Jet} {S : Set ℂ}
variable {U V G : ℂ → Jet} {f g : ℂ → ℤ → ℂ}
variable {ι : Type*} {l : Filter ι} {I : Set ℝ} {h : ℂ → ℂ}

open Growth

def dz (U : ℂ → Jet) (z : ℂ) : Jet := fun i n d => deriv (fun w => U w i n d) z

lemma cauchy_pnorm {F : ℂ → ℕ → ℂ} (hr : 0 < r) (hR : 0 ≤ R)
    (hf : ∀ d, AnalyticOnNhd ℂ (fun w => F w d) (closedBall z r))
    (hb : ∀ w ∈ closedBall z r, pnorm m R (F w) ≤ A) :
    pnorm m R (fun d => deriv (fun w => F w d) z) ≤ A/r := by
  have hs : z ∈ closedBall z r := mem_closedBall_self hr.le
  simp only [pnorm,mul_comm _ (R^_)] at hb ⊢
  exact cauchy_sum (F := fun d w => F w d) (p := fun d => R^d) hr
    (fun _ _ => pow_nonneg hR _) (fun _ _ => hf _) (fun d _ =>
    (hf d z hs).differentiableAt.hasDerivAt) hb

lemma arrange_part (T : Finset ℤ) (m : ℕ) (R : ℝ) (p : ℤ → ℝ) (u : Jet) (i : Channel) :
    ∑ n ∈ T, p n * pnorm m R (u i n) =
      ∑ j ∈ T ×ˢ Finset.range (m+1), (p j.1 * R^j.2) * ‖u i j.1 j.2‖ := by
  rw [Finset.sum_product]
  simp only [pnorm,Finset.mul_sum,mul_assoc]
  exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun d _ => by ring

lemma Hol.dz_bound (hu : Hol S U) (ho : IsOpen S)
    (hr : 0 < r) (hs : closedBall z r ⊆ S) (hR : 0 ≤ R)
    (hb : ∀ w ∈ closedBall z r, Fast.Budget m R A (U w)) :
    Fast.Budget m R (A/r) (dz U z) := by
  refine ⟨fun i n d hd => ?_,fun i T => ?_⟩
  · have he : (fun w => U w i n d) =ᶠ[𝓝 z] (fun _ => (0:ℂ)) := by
      filter_upwards [closedBall_mem_nhds z hr] with w hw
      exact (hb w hw).cut i n d hd
    rw [dz,he.deriv_eq,deriv_const']
  change ∑ n ∈ T, freq n * pnorm m R (dz U z i n) ≤ _
  rw [arrange_part]
  refine cauchy_sum (F := fun j : ℤ × ℕ => fun w => U w i j.1 j.2) hr
    (fun j _ => mul_nonneg (freq_pos _).le (pow_nonneg hR _))
    (fun j _ => ((hu i j.1 j.2).analyticOnNhd ho).mono hs)
    (fun j _ => ((hu i j.1 j.2).differentiableAt (ho.mem_nhds
      (hs (mem_closedBall_self hr.le)))).hasDerivAt) ?_
  intro w hw
  rw [← arrange_part]
  exact (hb w hw).bound i T

end Dependence
end DelayedHopf
