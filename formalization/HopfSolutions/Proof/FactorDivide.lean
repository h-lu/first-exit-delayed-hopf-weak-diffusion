module

public import HopfSolutions.Proof.FactorDisk

/-! Repeated analytic division with a quantitative zero count from two concentric circles. -/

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

lemma division (hz : f z = 0) (w : ℂ) : f w = dslope f z w * (w-z) := by
  rw [mul_comm,← smul_eq_mul,sub_smul_dslope,hz,sub_zero]

lemma Bound.divide (h : Bound f c (5*r) K) (hr : 0 < r)
    (hz : z ∈ ball c r) (h₀ : f z = 0) :
    Bound (dslope f z) c (5*r) (K/(4*r)) := by
  apply maximum (h.an.dslope z) (by positivity)
  intro w hw
  have ht := dist_triangle w z c
  rw [mem_sphere.mp hw] at ht
  have hm : 4*r ≤ ‖w-z‖ := by rw [← dist_eq_norm]; linarith [mem_ball.mp hz]
  have hb := h.le w (sphere_subset_closedBall hw)
  rw [division h₀ w,norm_mul] at hb
  exact (le_div_iff₀ (by positivity)).mpr
    ((mul_le_mul_of_nonneg_left hm (norm_nonneg _)).trans hb)

lemma divide_lower (hr : 0 < r) (hz : z ∈ ball c r) (h₀ : f z = 0)
    (hl : ∀ w ∈ sphere c r, v ≤ ‖f w‖) :
    ∀ w ∈ sphere c r, v/(2*r) ≤ ‖dslope f z w‖ := by
  intro w hw
  have ht := dist_triangle_right w z c
  rw [mem_sphere.mp hw] at ht
  have hm : ‖w-z‖ ≤ 2*r := by rw [← dist_eq_norm]; linarith [mem_ball.mp hz]
  have hb := hl w hw
  rw [division h₀ w,norm_mul] at hb
  exact (div_le_iff₀ (by positivity)).mpr
    (hb.trans (mul_le_mul_of_nonneg_left hm (norm_nonneg _)))

structure Split (f : ℂ → ℂ) (c : ℂ) (r K : ℝ) (n : ℕ) (Z : Fin n → ℂ) (G : ℂ → ℂ) : Prop where
  roots : ∀ i, Z i ∈ ball c r
  product : ∀ z, f z = G z * ∏ i, (z - Z i)
  bound : Bound G c (5*r) (K/(4*r)^n)
  regular : ∀ z ∈ ball c r, G z ≠ 0

lemma split_trivial (h : Bound f c (5*r) K) (hv : ∀ z ∈ ball c r, f z ≠ 0) :
    Split f c r K 0 Fin.elim0 f :=
  ⟨fun i => i.elim0,by simp,by simpa,hv⟩

lemma Split.insert {Z : Fin n → ℂ}
    (h : Split (dslope f z) c r (K/(4*r)) n Z G)
    (hz : z ∈ ball c r) (h₀ : f z = 0) :
    Split f c r K (n+1) (Fin.cons z Z) G := by
  refine ⟨?_,?_,?_,h.regular⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hz
    simpa using h.roots j
  · intro w
    rw [division h₀ w,h.product w,Fin.prod_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    ring
  rw [pow_succ',← div_div]
  exact h.bound

lemma split_exists (hr : 0 < r) (hv : 0 < v) (h : Bound f c (5*r) K)
    (hl : ∀ w ∈ sphere c r, v ≤ ‖f w‖) (hd : K < v*2^d) :
    ∃ n ≤ d, ∃ Z G, Split f c r K n Z G := by
  induction d generalizing K v f with
  | zero =>
    obtain ⟨z,hz⟩ := (NormedSpace.sphere_nonempty (x := c)).mpr hr.le
    have hu := h.le z (closedBall_subset_closedBall (by linarith : r ≤ 5*r)
      (sphere_subset_closedBall hz))
    have hh := hl z hz
    simp only [pow_zero,mul_one] at hd
    exact False.elim (hd.not_ge (hh.trans hu))
  | succ d ih =>
    by_cases he : ∀ z ∈ ball c r, f z ≠ 0
    · exact ⟨0,Nat.zero_le _,_,_,split_trivial h he⟩
    push Not at he
    obtain ⟨z,hz,h₀⟩ := he
    have hm : K/(4*r) < v/(2*r)*2^d := by
      rw [pow_succ] at hd
      field_simp
      linarith
    obtain ⟨n,hn,Z,G,hs⟩ := ih (by positivity) (h.divide hr hz h₀)
      (divide_lower hr hz h₀ hl) hm
    exact ⟨n+1,Nat.succ_le_succ hn,_,_,hs.insert hz h₀⟩

end Factor
end DelayedHopf
