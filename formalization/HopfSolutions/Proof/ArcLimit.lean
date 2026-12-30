module

public import HopfSolutions.Proof.ArcRegular

/-! Uniform convergence in time and diffusion, with all estimates preserved at the limit. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


variable {w z : ℂ} {r m d : ℝ} {E : Type} [NormedAddCommGroup E]

lemma geometric_limit [CompleteSpace E] {X : Type*} {S : Set X} {f : ℕ → X → E}
    {q B : ℝ} (hq : 0 ≤ q) (hl : q < 1)
    (hd : ∀ x ∈ S, ∀ n : ℕ, dist (f n x) (f (n+1) x) ≤ B*q^n) :
    TendstoUniformlyOn f (fun x => limUnder atTop (fun n => f n x)) atTop S := by
  have ht : Tendsto (fun n : ℕ => B*q^n/(1-q)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hl).const_mul B).div_const (1-q)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn x hx
  have hc := cauchySeq_of_le_geometric (f := fun n => f n x) _ _ hl (hd x hx)
  have hv := tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hc)
  rw [dist_comm]
  exact (dist_le_of_le_geometric_of_tendsto _ _ hl (hd x hx) hv n).trans_lt hn

lemma Rate.limit {f : ℕ → ℂ → E} {g : ℂ → E}
    (hf : ∀ n, Rate r (f n) m d)
    (hg : ∀ z, ‖z‖ ≤ r → Tendsto (fun n => f n z) atTop (𝓝 (g z))) :
    Rate r g m d := by
  refine ⟨fun z hz => le_of_tendsto (hg z hz).norm
    (Eventually.of_forall fun n => (hf n).val z hz),fun z hz v hv => ?_⟩
  exact le_of_tendsto ((hg z hz).sub (hg v hv)).norm
    (Eventually.of_forall fun n => (hf n).diff z hz v hv)

lemma Ball.limit {f : ℕ → State} {g : State}
    (hf : ∀ n, Ball w (f n))
    (hg : ∀ i, ∀ z ∈ disk, Tendsto (fun n => f n i z) atTop (𝓝 (g i z))) :
    Ball w g := by
  refine ⟨fun i z hz => shape_limit (hg i z hz)
    (Eventually.of_forall fun n => (hf n).shape i z hz),fun i r hr => ?_,fun i r hr => ?_⟩
  · apply Rate.limit (fun n => (hf n).low i r hr)
    exact fun z hz => (P.continuous.tendsto _).comp
      ((hg i z (hr.in_disk hz)).sub tendsto_const_nhds)
  apply Rate.limit (fun n => (hf n).high i r hr)
  exact fun z hz => (Arc.high.continuous.tendsto _).comp
    ((hg i z (hr.in_disk hz)).sub tendsto_const_nhds)

def iterate (n : ℕ) (w : ℂ) := (step w)^[n] (seed w)
def hat (w : ℂ) : State := fun i z => limUnder atTop fun n => iterate n w i z

lemma iterate_succ (n : ℕ) (w : ℂ) : iterate (n+1) w = step w (iterate n w) :=
  Function.iterate_succ_apply' ..

lemma iterate_regular (n : ℕ) : Regular (iterate n) := by
  induction n with
  | zero => exact seed_regular
  | succ n ih =>
    rw [show iterate (n+1) = fun w => step w (iterate n w) from funext (iterate_succ n)]
    exact ih.next

lemma initial_close {u v : State} (hu : Ball w u) (hv : Ball w v) : Close u v 1 := by
  have hh (i z) : u i z - v i z = residual w u i z - residual w v i z := by
    unfold residual; abel
  refine ⟨zero_le_one,fun i z hz => ?_,fun i z hz => ?_⟩ <;>
    rw [hh,map_sub] <;> apply (norm_sub_le ..).trans
  · apply (add_le_add ((hu.low i _ (disk_small hz)).val z le_rfl)
      ((hv.low i _ (disk_small hz)).val z le_rfl)).trans
    linarith only [sq_nonneg ‖z‖]
  apply (add_le_add ((hu.high i _ (disk_small hz)).val z le_rfl)
    ((hv.high i _ (disk_small hz)).val z le_rfl)).trans
  linarith only [sq_nonneg ‖z‖]

lemma iterate_close (hw : w ∈ zone) (n : ℕ) :
    Close (iterate n w) (iterate (n+1) w) (0.96^n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact initial_close ((iterate_regular _).ball hw) ((iterate_regular _).ball hw)
  | succ n ih =>
    rw [pow_succ',iterate_succ n,iterate_succ (n+1)]
    exact ih.step ((iterate_regular _).ball hw) ((iterate_regular _).ball hw) hw

lemma iterate_dist (hw : w ∈ zone) (i : Side) (hz : z ∈ disk) (n : ℕ) :
    dist (iterate n w i z) (iterate (n+1) w i z) ≤ 3*0.96^n := by
  rw [dist_eq_norm]
  apply ((iterate_close hw n).full ((iterate_regular _).ball hw)
    ((iterate_regular _).ball hw) i hz).trans
  have hn : ‖z‖^2 ≤ 1.5 := by nlinarith [(disk_small hz).2,norm_nonneg z]
  rw [← mul_assoc,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by linarith only [hn]) (by positivity)

lemma uniform_time (hw : w ∈ zone) (i : Side) :
    TendstoUniformlyOn (fun n z => iterate n w i z) (hat w i) atTop disk :=
  geometric_limit (by norm_num : (0:ℝ) ≤ 0.96) (by norm_num)
    (B := 3) (fun _ hz => iterate_dist hw i hz)

lemma uniform_param (i : Side) (hz : z ∈ disk) :
    TendstoUniformlyOn (fun n w => iterate n w i z) (fun w => hat w i z) atTop zone :=
  geometric_limit (by norm_num : (0:ℝ) ≤ 0.96) (by norm_num)
    (B := 3) (fun _ hw => iterate_dist hw i hz)

lemma hat_limit (hw : w ∈ zone) (i : Side) (hz : z ∈ disk) :
    Tendsto (fun n => iterate n w i z) atTop (𝓝 (hat w i z)) :=
  (uniform_time hw i).tendsto_at hz

lemma hat_regular : Regular hat := by
  refine ⟨fun hw => Ball.limit (fun n => (iterate_regular n).ball hw)
    (fun i _ hz => hat_limit hw i hz), fun {w} hw i => ?_, fun i {z} hz => ?_⟩
  · exact (uniform_time hw i).tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun n => (iterate_regular n).time hw i) disk_open
  exact (uniform_param i hz).tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n => (iterate_regular n).param i hz) zone_open

end Arc
end DelayedHopf
