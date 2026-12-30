module

public import HopfSolutions.Proof.OuterLift

/-! The chart gives spatial disks and a Lipschitz estimate for spatially dependent translations of complex time. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Outer

open DiskFlow Slit Carrier Taylor

variable {a : Data} {η χ χ₀ r R K B C D T δ ε s : ℝ} {t z w v : ℂ}
variable {i : Channel} {j : Side} {X : Space} {A : Waves} {W : Space → Factors}
variable {u b : State} {n k : ℕ}

variable {f : ℝ → ℂ}

lemma Box.plain (h : Box a η χ W X t r R B) (hw : ‖w-t‖ ≤ R) :
    (∀ x : ℝ, |x| ≤ r → onBranch a η (X+(x:Space)) w) ∧
    ∀ j, Disk r B (fun x => extended a W (X+(x:Space)) w .direct j) := by
  obtain ⟨L,hb,he,ha⟩ := h.chart
  exact ⟨fun x hx => (he x hx w hw).1,fun j => ⟨fun z => L j z w,
    fun z hz => ⟨ha (ψ := fun _ => w) differentiable_id analyticAt_const hz hw j,
      hb z hz w hw j⟩,fun x hx => (he x hx w hw).2 j⟩⟩

lemma move {F : ℂ → ℂ} (h : ∀ w : ℂ, ‖w-t‖ ≤ R → AnalyticAt ℂ F w ∧ ‖F w‖ ≤ B)
    (hR : 0 < R) (hw : ‖w‖ ≤ R/2) :
    ‖F (t+w)-F t‖ ≤ B/(R/2)*‖w‖ := by
  let G (z : ℂ) := F (t+z)
  have he (z : ℂ) (hz : ‖z‖ ≤ R) : AnalyticAt ℂ G z ∧ ‖G z‖ ≤ B := by
    obtain ⟨ha,hb⟩ := h (t+z) (by simpa)
    exact ⟨ha.comp (f := fun z => t+z) (by fun_prop),hb⟩
  have hd (z : ℂ) (hz : z ∈ Metric.closedBall (0:ℂ) (R/2)) :
      DifferentiableAt ℂ G z ∧ ‖deriv G z‖ ≤ B/(R/2) := by
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    refine ⟨(he z (by linarith)).1.differentiableAt,?_⟩
    simpa only [iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,one_mul,pow_one] using
      disk_estimate he (half_pos hR) (z := z) (by linarith) 1
  simpa only [G,add_zero,sub_zero] using
    Convex.norm_image_sub_le_of_norm_deriv_le (fun z hz => (hd z hz).1)
      (fun z hz => (hd z hz).2) (convex_closedBall ..) (Metric.mem_closedBall_self (half_pos hR).le)
      (show w ∈ Metric.closedBall (0:ℂ) (R/2) by simpa)

lemma Box.translate (h : Box a η χ W X t r R B) (hR : 0 < R)
    (hf : Disk r C f) (hc : C ≤ R/2) (j : Side) :
    Disk r (B/(R/2)*C)
      (fun x => extended a W (X+(x:Space)) (t+f x) .direct j -
        extended a W (X+(x:Space)) t .direct j) := by
  obtain ⟨L,hb,he,ha⟩ := h.chart
  obtain ⟨F,hg,hh⟩ := hf
  have ht (z : ℂ) (hz : ‖z‖ ≤ r) : ‖t+F z-t‖ ≤ R := by
    rw [add_sub_cancel_left]
    linarith [(hg z hz).2]
  have ht' : ‖t-t‖ ≤ R := by simpa using hR.le
  refine ⟨fun z => L j z (t+F z)-L j z t,fun z hz => ⟨?_,?_⟩,fun x hx => ?_⟩
  · exact (ha (ψ := fun z => t+F z) differentiable_id
      (analyticAt_const.add (hg z hz).1) hz (ht z hz) j).sub
      (ha (ψ := fun _ => t) differentiable_id analyticAt_const hz ht' j)
  · have he (w) (hw : ‖w-t‖ ≤ R) : AnalyticAt ℂ (L j z) w ∧ ‖L j z w‖ ≤ B :=
      ⟨ha (φ := fun _ => z) (ψ := id) (differentiable_const _) analyticAt_id hz hw j,hb z hz w hw j⟩
    have hp := (norm_nonneg _).trans (hb z hz t ht' j)
    exact (move he hR ((hg z hz).2.trans hc)).trans
      (mul_le_mul_of_nonneg_left (hg z hz).2 (by positivity))
  dsimp only
  rw [(he x hx _ (ht (x:ℂ) (by simpa using hx))).2,(he x hx _ ht').2,hh x hx]

def PairBox (a : Data) (η χ : ℝ) (W : Space → Factors)
    (X : Space) (t : ℂ) (r R B : ℝ) : Prop :=
  Box a η χ W X t r R B ∧ Box a η χ W X (conj t) r R B

lemma PairBox.flip (h : PairBox a η χ W X t r R B) :
    PairBox a η χ W X (conj t) r R B := ⟨h.2,by simpa using h.1⟩

lemma PairBox.plain (h : PairBox a η χ W X t r R B) (hw : ‖w-t‖ ≤ R) (i j) :
    Disk r B (fun x => extended a W (X+(x:Space)) w i j) := by
  cases i
  · exact (h.1.plain hw).2 j
  have hm := (h.2.plain (w := conj w) (by rwa [← map_sub,Complex.norm_conj])).2 j
  exact hm.mirror

lemma PairBox.translate (h : PairBox a η χ W X t r R B) (hR : 0 < R)
    (hf : Disk r C f) (hc : C ≤ R/2) (i j) :
    Disk r (B/(R/2)*C)
      (fun x => extended a W (X+(x:Space)) (t+f x) i j -
        extended a W (X+(x:Space)) t i j) := by
  cases i
  · exact h.1.translate hR hf hc j
  apply (h.2.translate hR hf.mirror hc j).mirror.congr
  intro x _
  simp only [map_sub,extended,Channel.coeff,id_eq,map_add]

end Outer
end DelayedHopf
