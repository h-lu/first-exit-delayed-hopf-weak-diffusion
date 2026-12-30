module

public import HopfSolutions.Proof.PicardWeight

/-! Integral stability on a direct segment from the zero initial condition. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Iteration


open Contour
variable {a : Data} {η b e k L : ℝ} {z : ℂ} {f g : ℂ → ℂ}

lemma K_cont (a : Data) (η : ℝ) (j : ℤ) (z : ℂ) : Continuous (K a η j z) := by
  unfold K
  have := (quad_diff a η j).continuous
  fun_prop

lemma J_diff (ha : a.Valid) (hb : Apex a b) (he : -a.T ≤ e)
    (hf : Approximable (wedge a b e) f) (hg : Approximable (wedge a b e) g)
    (hη : 0 < η) (hk : 0 < k) (hL : 0 ≤ L)
    (h : ∀ v ∈ wedge a b e, ‖f v-g v‖ ≤ L*timeWeight a η k v)
    (hz : z ∈ wedge a b e) (j : ℤ) :
    ‖J a η j f z-J a η j g z‖ ≤ 2*(L*timeWeight a η k z*(eps η/k)) := by
  obtain ⟨α,hα,ht,hw⟩ := entry_slope ha hb hz
  let l := z.re+a.T
  let d := Contour.along α
  let c := weight a η (omega a η j) z
  have hl : 0 ≤ l := by unfold l; linarith [(wedge_time ha hb hz).1]
  have hv : ∀ t ∈ Icc 0 l, walk z d t ∈ wedge a b e := hw
  have hi : walk z d l = -(a.T:ℂ) := ht
  have hK := (K_cont a η j z).continuousOn (s := wedge a b e)
  have hj : J a η j f z - J a η j g z =
      piece z d l (fun v => K a η j z v*(f v-g v)) := by
    rw [J_step ha hb he hf hl hv,J_step ha hb he hg hl hv,hi,J_zero,J_zero,
      mul_zero,zero_add,zero_add,piece,piece,piece,← intervalIntegral.integral_sub
      (piece_integrable (f := fun t => K a η j z t*f t) hl (hK.mul hf.continuousOn) hv)
      (piece_integrable (f := fun t => K a η j z t*g t) hl (hK.mul hg.continuousOn) hv)]
    simp only [mul_sub]
  rw [hj]
  have hd : ‖d‖ ≤ 2 := along_norm (hα.trans (by linarith [hb.slope,ha.p_lt_one]))
  have hc : Continuous (fun v => L*(c v*timeWeight a η k v)) := by
    have hc' : Continuous c := weight_cont ..
    unfold timeWeight
    fun_prop
  have hs (t : ℝ) (ht : t ∈ Icc 0 l) : ‖K a η j z (walk z d t)*(f (walk z d t)-g (walk z d t))‖ ≤
      L*(c (walk z d t)*timeWeight a η k (walk z d t)) := by
    rw [norm_mul,K_norm ha,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h _ (hv t ht)) (weight_pos ..).le
  apply (piece_norm hl hc hd hs).trans
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  have hf' := mul_nonneg hL (timeWeight_pos a η k z).le
  apply exponential_length (z := z) (α := α) hl (div_pos (eps_pos hη) hk) hf' hc
  intro t h₁
  rw [mul_assoc L]
  exact mul_le_mul_of_nonneg_left (time_kernel ha hb hη hk hz hα (omega_le ha η j) h₁.1) hL

end Iteration
end DelayedHopf
