module

public import HopfSolutions.Proof.BranchUnique

/-! Spatial coefficients of an analytic lift on a disk. The displacement on the real axis is unchanged. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Taylor

open Growth

variable {r R h C B K x y : ℝ} {n d k m : ℕ} {t z w : ℂ}
variable {f g : ℝ → ℂ} {F G : ℂ → ℂ} {I : Set ℂ} {u v : ℂ → ℝ → ℂ}


def coef (f : ℝ → ℂ) (d : ℕ) := iteratedDeriv d f 0 / (d.factorial:ℂ)

@[simp] lemma coef_zero (f : ℝ → ℂ) : coef f 0 = f 0 := by simp [coef]

def Disk (r C : ℝ) (f : ℝ → ℂ) : Prop :=
  ∃ F : ℂ → ℂ, (∀ z : ℂ, ‖z‖ ≤ r → AnalyticAt ℂ F z ∧ ‖F z‖ ≤ C) ∧
    ∀ x : ℝ, |x| ≤ r → F x = f x

lemma agree (hr : |x| < r) (he : ∀ y : ℝ, |y| ≤ r → F y = f y) :
    f =ᶠ[𝓝 x] fun y => F y := by
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hr)] with y hy
  exact (he y hy.le).symm

lemma iter_restrict (ha : AnalyticAt ℂ F x) (he : f =ᶠ[𝓝 x] fun y => F y) (n : ℕ) :
    iteratedDeriv n f =ᶠ[𝓝 x] fun y => iteratedDeriv n F y := by
  induction n with
  | zero => simpa using he
  | succ n ih =>
    rw [iteratedDeriv_succ,iteratedDeriv_succ]
    filter_upwards [eventually_eventually_nhds.mpr ih,
      Complex.continuous_ofReal.continuousAt.tendsto.eventually
        (Geometry.iter_analytic ha n).eventually_analyticAt] with y hy hf
    exact (hf.differentiableAt.hasDerivAt.comp_ofReal.congr_of_eventuallyEq hy).deriv

lemma disk_estimate (hf : ∀ z : ℂ, ‖z‖ ≤ r → AnalyticAt ℂ F z ∧ ‖F z‖ ≤ C)
    (hR : 0 < R) (hz : R + ‖z‖ ≤ r) (n : ℕ) :
    ‖iteratedDeriv n F z‖ ≤ n.factorial*C/R^n := by
  have hs : Metric.closedBall z R ⊆ Metric.closedBall (0:ℂ) r :=
    Metric.closedBall_subset_closedBall' (by rwa [dist_zero_right])
  have ht (w) (hw : w ∈ Metric.closedBall z R) := hf w
    (by simpa only [Metric.mem_closedBall,dist_zero_right] using hs hw)
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR
    (DifferentiableOn.diffContOnCl_ball (fun w hw =>
      (ht w hw).1.differentiableAt.differentiableWithinAt) Subset.rfl)
    (fun w hw => (ht w (Metric.sphere_subset_closedBall hw)).2)

namespace Disk

lemma mono (hf : Disk r C f) (hr : R ≤ r) (hc : C ≤ K) : Disk R K f := by
  obtain ⟨F,ha,he⟩ := hf
  exact ⟨F,fun z hz => ⟨(ha z (hz.trans hr)).1,(ha z (hz.trans hr)).2.trans hc⟩,
    fun x hx => he x (hx.trans hr)⟩

lemma analytic (hf : Disk r C f) (hx : |x| < r) : AnalyticAt ℝ f x := by
  obtain ⟨F,ha,he⟩ := hf
  have hc := (ha x (by simpa using hx.le)).1
  exact ((hc.restrictScalars (𝕜 := ℝ)).comp (f := Complex.ofRealCLM)
    (Complex.ofRealCLM.analyticAt _)).congr (agree hx he).symm

lemma an (hf : Disk r C f) (hr : 0 < r) : AnalyticAt ℝ f 0 :=
  hf.analytic (by simpa)

lemma real_le (hf : Disk r C f) (hx : |x| ≤ r) : ‖f x‖ ≤ C := by
  obtain ⟨F,ha,he⟩ := hf
  rw [← he x hx]
  exact (ha x (by simpa)).2

lemma bound (hf : Disk r C f) (hr : 0 < r) (n : ℕ) : ‖coef f n‖ ≤ C/r^n := by
  obtain ⟨F,ha,he⟩ := hf
  have ht := (iter_restrict (ha 0 (by simp [hr.le])).1 (agree (by simpa : |(0:ℝ)| < r) he) n)
  have h := disk_estimate ha hr (z := 0) (by simp) n
  simp only [coef,ht.self_of_nhds,Complex.ofReal_zero,norm_div,Complex.norm_natCast]
  rw [div_le_iff₀ (by positivity)]
  exact h.trans_eq (by ring)
end Disk

end Taylor
end DelayedHopf
