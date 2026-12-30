module

public import HopfSolutions.Proof.EvenRegular

/-! Uniform convergence of the even Picard iterations, in time and in the complex parameter. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace EvenFlow

open Arc


def budget (h k : ℂ) := max ‖h‖ ‖k‖
lemma budget_ok (h k : ℂ) : Budget h k (budget h k) := ⟨le_max_left ..,le_max_right ..⟩
def approx (h k : ℂ) (n : ℕ) (w : ℂ) : Fields := (next w h k)^[n] 0
def sol (h k : ℂ) (w : ℂ) : Fields := fun x => limUnder atTop fun n => approx h k n w x

variable {w : ℂ} {x : ℝ}

lemma succ (h k : ℂ) (n : ℕ) (w : ℂ) :
    approx h k (n+1) w = next w h k (approx h k n w) :=
  Function.iterate_succ_apply' ..

lemma approx_family (h k : ℂ) (n : ℕ) : Family (approx h k n) (24*budget h k) := by
  induction n with
  | zero => exact zero_family (mul_nonneg (by norm_num) (budget_ok h k).nn)
  | succ n ih =>
    rw [show approx h k (n+1) = _ from funext (succ h k n)]
    exact ih.advance (budget_ok h k)

def steps (h k : ℂ) (n : ℕ) := (48*budget h k)*(1/2:ℝ)^n

lemma steps_succ (h k : ℂ) (n : ℕ) : steps h k (n+1) = 0.5*steps h k n := by
  unfold steps; rw [pow_succ]; ring

lemma steps_nn (h k : ℂ) (n : ℕ) : 0 ≤ steps h k n := by
  have := (budget_ok h k).nn
  unfold steps
  positivity

lemma approx_gap (hw : w ∈ zone) (h k : ℂ) (n : ℕ) :
    Size (steps h k n) (approx h k n w - approx h k (n+1) w) := by
  induction n with
  | zero =>
    rw [show steps h k 0 = 2*(24*budget h k) by unfold steps; ring]
    exact size_sub ((approx_family ..).size w hw) ((approx_family ..).size w hw)
  | succ n ih =>
    rw [steps_succ,succ h k n,succ h k (n+1)]
    exact contract hw h k ((approx_family ..).cont w hw) ((approx_family ..).cont w hw)
      (steps_nn h k n) ih

lemma approx_dist (hw : w ∈ zone) (h k : ℂ) (hx : x ∈ Span) (n : ℕ) :
    dist (approx h k n w x) (approx h k (n+1) w x) ≤
      48*budget h k*W 1*(1/2:ℝ)^n := by
  rw [dist_eq_norm]
  apply (approx_gap hw h k n x hx).trans
  exact (mul_le_mul_of_nonneg_left (W_mon hx.2 le_rfl) (steps_nn h k n)).trans_eq
    (by unfold steps; ring)

lemma uniform_x (hw : w ∈ zone) (h k : ℂ) :
    TendstoUniformlyOn (fun n => approx h k n w) (sol h k w) atTop Span :=
  geometric_limit (by norm_num) one_half_lt_one (B := 48*budget h k*W 1)
    (fun _ hx => approx_dist hw h k hx)

lemma uniform_w (h k : ℂ) (hx : x ∈ Span) :
    TendstoUniformlyOn (fun n w => approx h k n w x) (fun w => sol h k w x) atTop zone :=
  geometric_limit (by norm_num) one_half_lt_one (B := 48*budget h k*W 1)
    (fun _ hw => approx_dist hw h k hx)

lemma sol_limit (hw : w ∈ zone) (h k : ℂ) (hx : x ∈ Span) :
    Tendsto (fun n => approx h k n w x) atTop (𝓝 (sol h k w x)) :=
  (uniform_x hw h k).tendsto_at hx

lemma sol_cont (hw : w ∈ zone) (h k : ℂ) : ContinuousOn (sol h k w) Span :=
  (uniform_x hw h k).continuousOn
    (Frequently.of_forall fun n => (approx_family h k n).cont w hw)

lemma sol_shapes (hw : w ∈ zone) (h k : ℂ) : Shapes (sol h k w) := by
  intro x hx
  have hu := (sol_limit hw h k hx).snd_nhds.fst_nhds
  have hv := (sol_limit hw h k hx).snd_nhds.snd_nhds
  have hs (n) := (approx_family h k n).shapes w hw x hx
  exact ⟨shape_limit hu (Eventually.of_forall fun n => (hs n).1),
    tendsto_nhds_unique_of_eventuallyEq (((atMode 0).continuous.tendsto _).comp hu)
      tendsto_const_nhds (Eventually.of_forall fun n => (hs n).2.1),
    shape_limit hv (Eventually.of_forall fun n => (hs n).2.2)⟩

lemma sol_param (h k : ℂ) (hx : x ∈ Span) :
    DifferentiableOn ℂ (fun w => sol h k w x) zone :=
  (uniform_w h k hx).tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n => (approx_family h k n).param x hx) zone_open


lemma sol_gap (hw : w ∈ zone) (h k : ℂ) (n : ℕ) :
    Size (2*steps h k n) (approx h k n w-sol h k w) := by
  intro x hx
  have hg (m : ℕ) : dist (approx h k m w x) (approx h k (m+1) w x) ≤
      48*budget h k*W x*(1/2:ℝ)^m := by
    rw [dist_eq_norm]
    exact (approx_gap hw h k m x hx).trans_eq (by unfold steps; ring)
  rw [Pi.sub_apply,← dist_eq_norm]
  exact (dist_le_of_le_geometric_of_tendsto _ _ one_half_lt_one hg
    (sol_limit hw h k hx) n).trans_eq (by unfold steps; ring)

lemma sol_eq (hw : w ∈ zone) (h k : ℂ) (hx : x ∈ Span) :
    sol h k w x = next w h k (sol h k w) x := by
  have ht : Tendsto (fun n => approx h k (n+1) w x) atTop (𝓝 (sol h k w x)) :=
    (sol_limit hw h k hx).comp (tendsto_add_atTop_nat 1)
  have hb : Tendsto (fun n => 0.5*(2*steps h k n)*W x) atTop (𝓝 0) := by
    simpa [steps] using ((((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) one_half_lt_one).const_mul (48*budget h k)).const_mul 2
      ).const_mul 0.5).mul_const (W x)
  apply tendsto_nhds_unique ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => norm_nonneg _)
  refine Eventually.of_forall fun n => ?_
  simp only [succ h k n]
  exact contract hw h k ((approx_family h k n).cont w hw) (sol_cont hw h k)
    (mul_nonneg (by norm_num) (steps_nn h k n)) (sol_gap hw h k n) x hx

end EvenFlow
end DelayedHopf
