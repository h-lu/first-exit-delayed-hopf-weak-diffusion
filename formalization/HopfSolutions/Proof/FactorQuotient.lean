module

public import HopfSolutions.Proof.FactorDivide

/-! Uniform control of the unit and its reciprocal, with all zeros on the interior counted. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Factor

open Metric

variable {a : Data} {b : Setup} {η χ χ₀ B K M A s t r R v u x y ε δ : ℝ}
variable {z w c : ℂ} {f g G : ℂ → ℂ} {F : ℕ → ℂ → ℂ} {m n d : ℕ}
variable {e p : ℕ → ℝ} {U : ℕ → Trajectory} {u₀ : Trajectory}

variable {Z : Fin n → ℂ}

lemma product_upper (hz : ∀ i, Z i ∈ ball c r) (hw : w ∈ sphere c r) :
    ‖∏ i, (w-Z i)‖ ≤ (2*r)^n := by
  rw [norm_prod]
  have ht (i : Fin n) : ‖w-Z i‖ ≤ 2*r := by
    rw [← dist_eq_norm]
    exact (dist_triangle_right w (Z i) c).trans (by
      linarith [mem_sphere.mp hw,mem_ball.mp (hz i)])
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => norm_nonneg (w-Z i)) (fun i _ => ht i)

lemma Split.inverse (h : Split f c r K n Z G) (hr : 0 < r) (hv : 0 < v)
    (hl : ∀ w ∈ sphere c r, v ≤ ‖f w‖) : Bound (fun z => (G z)⁻¹) c r ((2*r)^n/v) := by
  have hn (z : ℂ) (hz : z ∈ closedBall c r) : G z ≠ 0 := by
    rcases (mem_closedBall.mp hz).eq_or_lt with he|ht
    · intro he'
      have hu := hl z (mem_sphere.mpr he)
      rw [h.product,he',zero_mul,norm_zero] at hu
      exact hv.not_ge hu
    exact h.regular z (mem_ball.mpr ht)
  apply maximum (fun z hz => ((h.bound.mono (by linarith : r ≤ 5*r)).an z hz).inv
    (hn z hz)) hr
  intro w hw
  have ht := hl w hw
  rw [h.product w,norm_mul] at ht
  have hp := norm_pos_iff.mpr (hn w (sphere_subset_closedBall hw))
  have hu := ht.trans (mul_le_mul_of_nonneg_left (product_upper h.roots hw) hp.le)
  rw [Pi.inv_apply,norm_inv,inv_eq_one_div]
  exact (div_le_div_iff₀ hp hv).mpr (by simpa only [one_mul,mul_one,mul_comm] using hu)

def cost (K r v : ℝ) (n : ℕ) :=
  K/(4*r)^n + (2*r)^n/v + K/(4*r)^n/r

lemma Split.estimate (h : Split f c r K n Z G) (hr : 0 < r) (hv : 0 < v)
    (hl : ∀ w ∈ sphere c r, v ≤ ‖f w‖) (hz : z ∈ ball c r) :
    ‖G z‖ + ‖G z‖⁻¹ + ‖deriv G z‖ ≤ cost K r v n := by
  have hh := mem_ball.mp hz
  have ht := (h.inverse hr hv hl).le z (ball_subset_closedBall hz)
  rw [norm_inv] at ht
  exact add_le_add (add_le_add (h.bound.le z (mem_closedBall.mpr (by linarith))) ht)
    (h.bound.deriv hr (by linarith))

lemma cost_bound (K r v : ℝ) (d : ℕ) : ∃ M > (0:ℝ), ∀ n ≤ d, cost K r v n ≤ M := by
  obtain ⟨M,hM⟩ := ((Set.finite_Iic d).image (cost K r v)).bddAbove
  exact ⟨max 1 M,lt_max_of_lt_left one_pos,fun n hn =>
    le_max_of_le_right (hM ⟨n,hn,rfl⟩)⟩

lemma count_bound (K : ℝ) (hv : 0 < v) : ∃ d : ℕ, K < v*2^d := by
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (K/v) (by norm_num : (1:ℝ) < 2)
  exact ⟨d,by rw [mul_comm]; exact (div_lt_iff₀ hv).mp hd⟩

end Factor
end DelayedHopf
