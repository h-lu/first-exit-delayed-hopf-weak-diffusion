module

public import HopfSolutions.Proof.ArcAverage
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Holomorphic dependence of a Bochner integral using an integrable bound on the values. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


open Metric
variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [NormedSpace ℝ E] {μ : Measure X}
  {S : Set ℂ} {f : ℂ → X → E} {z : ℂ}

def derivFirst (f : ℂ → X → E) (z : ℂ) (x : X) := deriv (fun w => f w x) z

omit [NormedSpace ℝ E] in
lemma derivFirst_meas (hS : IsOpen S) (hz : z ∈ S)
    (hi : ∀ w ∈ S, Integrable (f w) μ)
    (hd : ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun w => f w x) S) :
    AEStronglyMeasurable (derivFirst f z) μ := by
  let g := fun w => if w ∈ S then f w else 0
  have hg (w : ℂ) : AEStronglyMeasurable (g w) μ := by
    dsimp [g]
    split
    · exact (hi _ ‹_›).aestronglyMeasurable
    exact aestronglyMeasurable_zero
  have hh : Tendsto (fun t : ℂ => z+t) (𝓝[≠] 0) (𝓝 z) := by
    simpa using (tendsto_const_nhds (x := z)).add
      (show Tendsto (fun t : ℂ => t) (𝓝[≠] 0) (𝓝 0) from nhdsWithin_le_nhds)
  refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0:ℂ))
    (f := fun t x => t⁻¹ • (g (z+t) x - f z x))
    (fun t => ((hg _).sub (hi z hz).aestronglyMeasurable).const_smul _) (hd.mono ?_)
  intro x hx
  apply (hasDerivAt_iff_tendsto_slope_zero.mp
    (hx.differentiableAt (hS.mem_nhds hz)).hasDerivAt).congr'
  filter_upwards [hh.eventually (hS.eventually_mem hz)] with t ht
  simp only [g,ite_eq_left ht]

lemma average_deriv {b : X → ℝ} (hS : IsOpen S) (hz : z ∈ S)
    (hi : ∀ w ∈ S, Integrable (f w) μ) (hb : Integrable b μ)
    (hd : ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun w => f w x) S)
    (hn : ∀ᵐ x ∂μ, ∀ w ∈ S, ‖f w x‖ ≤ b x) :
    Integrable (derivFirst f z) μ ∧
    HasDerivAt (fun w => ∫ x, f w x ∂μ) (∫ x, derivFirst f z x ∂μ) z := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hS.mem_nhds hz)
  have hr' := half_pos hr
  have ht (w : ℂ) (hw : w ∈ closedBall z (r/2)) : closedBall w (r/2) ⊆ S :=
    (closedBall_subset_closedBall' (show r/2 + dist w z ≤ r by
      linarith only [mem_closedBall.mp hw])).trans hs
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (closedBall_mem_nhds z hr') ((hS.eventually_mem hz).mono (fun w hw =>
      (hi w hw).aestronglyMeasurable)) (hi _ hz) (derivFirst_meas hS hz hi hd)
    ((hd.and hn).mono ?_) (hb.div_const (r/2)) (hd.mono ?_)
  · rintro x ⟨hd',hn'⟩ w hw
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr'
      (hd'.mono (closure_ball_subset_closedBall.trans (ht w hw))).diffContOnCl
      (fun y hy => hn' y (ht w hw (sphere_subset_closedBall hy)))
  intro x hx w hw
  exact (hx.differentiableAt (hS.mem_nhds (ht w hw (mem_closedBall_self hr'.le)))).hasDerivAt

lemma diff_average {b : X → ℝ} (hS : IsOpen S)
    (hi : ∀ w ∈ S, Integrable (f w) μ) (hb : Integrable b μ)
    (hd : ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun w => f w x) S)
    (hn : ∀ᵐ x ∂μ, ∀ w ∈ S, ‖f w x‖ ≤ b x) :
    DifferentiableOn ℂ (fun w => ∫ x, f w x ∂μ) S :=
  fun _ hz => (average_deriv hS hz hi hb hd hn).2.differentiableAt.differentiableWithinAt

end Arc
end DelayedHopf
