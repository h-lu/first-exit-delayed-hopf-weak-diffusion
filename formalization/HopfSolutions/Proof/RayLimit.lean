module

public import HopfSolutions.Proof.RayAction

/-! Uniform convergence of the integrated products, including the double zero and the two axes. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace DiskFlow


open Carrier

variable {u : State} {D M B : ℝ} {v : ℂ}

def Safe (B D : ℝ) (u : State) (v : ℂ) : Prop :=
  ‖v‖ ≤ B ∧ (‖v‖+D)*Clock.speed ‖u .plus‖ ‖u .minus‖ < 1

def integral (u : State) (v : ℂ) (i : Side) :=
  limUnder atTop (fun n => approx u n v i)

lemma Safe.bound (hv : Safe B D u v) (hD : 0 < D) (n : ℕ) :
    RadialBound ‖v‖ D⁻¹ (iterate u n) := by
  obtain ⟨_,h⟩ := major u hD hv.2
  exact fun z hz i => (h.iterate_le n i hz).trans (h.bound _ _ hz)

lemma Safe.difference (hv : Safe B D u v) (hD : 0 < D) (n : ℕ) :
    Close ‖v‖ D⁻¹ (2*D⁻¹*(1/2:ℝ)^n) (iterate u n) (iterate u (n+1)) := by
  induction n with
  | zero =>
    rw [pow_zero,mul_one]
    exact distance_zero (by positivity) (hv.bound hD 0) (hv.bound hD 1)
  | succ n ih =>
    rw [show 2*D⁻¹*(1/2:ℝ)^(n+1) = 2*D⁻¹*(1/2:ℝ)^n/2 by rw [pow_succ]; ring]
    have h := contract u (hv.bound hD n) (hv.bound hD (n+1))
      (regular _ _ _) (regular _ _ _) (by positivity) ih
    rw [← succ,← succ] at h
    exact h

lemma Safe.geometric (hv : Safe B D u v) (hD : 0 < D) (i : Side) (n : ℕ) :
    dist (approx u n v i) (approx u (n+1) v i) ≤ ratio D⁻¹ B * (1/2:ℝ)^n :=
  action_error (hv.difference hD n) (regular _ _ _) (regular _ _ _) (by positivity) le_rfl hv.1 i

lemma Safe.converges (hv : Safe B D u v) (hD : 0 < D) (i : Side) :
    Tendsto (fun n => approx u n v i) atTop (𝓝 (integral u v i)) := by
  have hc := cauchySeq_of_le_geometric (f := fun n => approx u n v i) _ _
    one_half_lt_one (hv.geometric hD i)
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hc)

lemma Safe.norm (hv : Safe B D u v) (hD : 0 < D) (i : Side) :
    ‖integral u v i‖ ≤ ‖v‖*(3*D⁻¹) :=
  le_of_tendsto (hv.converges hD i).norm (Eventually.of_forall fun n =>
    action_bound (hv.bound hD n) le_rfl i)

lemma uniform {X : Type*} {S : Set X} {u : X → State} {v : X → ℂ}
    (hD : 0 < D) (h : ∀ z ∈ S, Safe B D (u z) (v z)) (i) :
    TendstoUniformlyOn (fun n z => approx (u z) n (v z) i)
      (fun z => integral (u z) (v z) i) atTop S := by
  have hh : Tendsto (fun n : ℕ => ratio D⁻¹ B*(1/2:ℝ)^n/(1-1/2)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) one_half_lt_one).const_mul
        (ratio D⁻¹ B)).div_const (1-1/2)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [hh.eventually (gt_mem_nhds hε)] with n hn z hz
  rw [dist_comm]
  exact lt_of_le_of_lt (dist_le_of_le_geometric_of_tendsto _ _ one_half_lt_one
    ((h z hz).geometric hD i) ((h z hz).converges hD i) n) hn

lemma regular_integral {S : Set ℂ} (hS : IsCompact S) {u : ℂ → State}
    (hu : ∀ i, Approximable S fun z => u z i)
    {v : ℂ → ℂ} (hv : Approximable S v)
    (hD : 0 < D) (h : ∀ z ∈ S, Safe B D (u z) (v z)) (i) :
    Approximable S fun z => integral (u z) (v z) i :=
  Approximable.limit (uniform hD h i) (Eventually.of_forall fun n =>
    approx_action hS hu n i hv)

lemma continuous_integral {X : Type*} [TopologicalSpace X] {S : Set X}
    {u : X → State} {v : X → ℂ} (hu : ContinuousOn u S) (hv : ContinuousOn v S)
    (hD : 0 < D) (h : ∀ z ∈ S, Safe B D (u z) (v z)) (i) :
    ContinuousOn (fun z => integral (u z) (v z) i) S :=
  (uniform hD h i).continuousOn (Eventually.of_forall fun n =>
    (continuous_approx n i).comp_continuousOn (hu.prodMk hv)).frequently


lemma determined (hv : Safe B D u v) (hD : 0 < D)
    {f : ℂ → State} (hf : Regular ‖v‖ f)
    (he : ∀ w, ‖w‖ ≤ ‖v‖ → ∀ i, step u f w i = f w i) (i : Side) :
    integral u v i = action f v i := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) ‖v‖).exists_bound_of_continuousOn
    (show ContinuousOn f _ from continuousOn_pi.mpr hf)
  let M := max C D⁻¹
  have hm : 0 ≤ M := (inv_nonneg.mpr hD.le).trans (le_max_right ..)
  have hg : RadialBound ‖v‖ M f := fun w hw j => (norm_le_pi_norm (f w) j).trans
    ((hC w (by simpa [Metric.mem_closedBall] using hw)).trans (le_max_left ..))
  have hu (n) : RadialBound ‖v‖ M (iterate u n) :=
    fun w hw j => (hv.bound hD n w hw j).trans (le_max_right ..)
  have hc (n : ℕ) : Close ‖v‖ M (2*M*(1/2:ℝ)^n) (iterate u n) f := by
    induction n with
    | zero => rw [pow_zero,mul_one]; exact distance_zero hm (hu 0) hg
    | succ n ih =>
      intro w hw j
      rw [succ,show 2*M*(1/2:ℝ)^(n+1) = 2*M*(1/2:ℝ)^n/2 by rw [pow_succ]; ring]
      have h := contract u (hu n) hg (regular _ _ _) hf (by positivity) ih w hw j
      rw [he w hw] at h
      exact h
  have ht : Tendsto (fun n : ℕ => ratio M B*(1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) one_half_lt_one).const_mul (ratio M B)
  apply tendsto_nhds_unique (hv.converges hD i)
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun n =>
    action_error (hc n) (regular _ _ _) hf hm le_rfl hv.1 i) ht

end DiskFlow
end DelayedHopf
