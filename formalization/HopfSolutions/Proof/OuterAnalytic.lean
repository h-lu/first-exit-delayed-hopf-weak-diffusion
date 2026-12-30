module

public import HopfSolutions.Proof.OuterZone

/-! Analyticity of the finite continuation along an arbitrary analytic time argument. -/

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

lemma local_approx {f : ℂ → ℂ} (hr : 0 < r) (hf : ∀ z ∈ Metric.closedBall t r, AnalyticAt ℂ f z) :
    Approximable (Metric.closedBall t (r/2)) f := by
  let R : NNReal := ⟨r,hr.le⟩
  have h : DifferentiableOn ℂ f (Metric.closedBall t (R:ℝ)) :=
    fun z hz => (hf z hz).differentiableAt.differentiableWithinAt
  let d : NNReal := ⟨3*r/4,by positivity⟩
  have hd : (d:ENNReal) < R := ENNReal.coe_lt_coe.mpr (show 3*r/4 < r by linarith)
  have hm := (h.hasFPowerSeriesOnBall hr).tendstoUniformlyOn' hd
  refine Approximable.limit (hm.mono (Metric.closedBall_subset_ball
    (show r/2 < 3*r/4 by linarith))) (Eventually.of_forall fun n => Approximable.of_entire ?_)
  unfold FormalMultilinearSeries.partialSum
  refine Differentiable.fun_sum fun k _ => ?_
  simp only [FormalMultilinearSeries.apply_eq_prod_smul_coeff,Finset.prod_const]
  fun_prop

lemma analytic_sum {p : ℂ → State} {q : ℂ → ℂ} (hp : ∀ i, Differentiable ℂ fun z => p z i)
    (hq : AnalyticAt ℂ q z) (hD : 0 < D) (hg : ∀ᶠ w in 𝓝 z, Good (p w) (q w) D n)
    (j : Side) : AnalyticAt ℂ (fun w => sum (p w) (q w) n j) z := by
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hq.eventually_analyticAt.and hg)
  have he := local_approx hr (fun x hx => (h hx).1)
  have hs := approx_sum (isCompact_closedBall z (r/2)) (p := p)
    (fun i => Approximable.of_entire (hp i)) he hD
    (k := n) (fun x hx => (h (Metric.closedBall_subset_closedBall (half_le_self hr.le) hx)).2)
  exact (hs.2 j).analytic Metric.isOpen_ball Metric.ball_subset_closedBall z
    (Metric.mem_ball_self (half_pos hr))

def lift (a : Data) (η χ : ℝ) (X : Space) (n : ℕ) (j : Side) (z t : ℂ) :=
  Complex.exp (a.lam*t) * (feed a η X z j *
    Complex.exp (beta χ * sum (datum a η X z) (hop a n t) n j))

lemma lift_analytic {φ ψ : ℂ → ℂ} (hφ : Differentiable ℂ φ) (hψ : AnalyticAt ℂ ψ z)
    (hD : 0 < D) (hg : ∀ᶠ w in 𝓝 z, Valid a n D K (datum a η X (φ w),ψ w)) (j : Side) :
    AnalyticAt ℂ (fun w => lift a η χ X n j (φ w) (ψ w)) z := by
  have he := analytic_sum (n := n) (p := fun w => datum a η X (φ w))
    (q := fun w => hop a n (ψ w)) (fun i => (analytic_datum a η X i).comp hφ)
    (((hop_diff a n).analyticAt _).comp hψ) hD (hg.mono fun _ hh => hh.good) j
  have hf : AnalyticAt ℂ (fun w => feed a η X (φ w) j) z :=
    ((analytic_feed a η X j).comp hφ).analyticAt _
  exact (analyticAt_const.mul hψ).cexp.mul (hf.mul (analyticAt_const.mul he).cexp)

def upper (a : Data) (χ₀ B C K : ℝ) :=
  Real.exp (‖a.lam‖*B)*(C*Real.exp ((1+χ₀)*K))

lemma lift_bound (hχ : |χ| ≤ χ₀) (ht : ‖t‖ ≤ B) (hf : ‖feed a η X z j‖ ≤ C)
    (hh : Valid a n D K (datum a η X z,t)) :
    ‖lift a η χ X n j z t‖ ≤ upper a χ₀ B C K := by
  have hb : ‖beta χ‖ ≤ 1+χ₀ := by
    apply (norm_add_le 1 (Complex.I*(χ:ℂ))).trans
    simpa
  have hk : ‖sum (datum a η X z) (hop a n t) n j‖ ≤ K :=
    (norm_le_pi_norm _ j).trans hh.size
  have hc := (norm_nonneg _).trans hf
  rw [lift,norm_mul,norm_mul,Complex.norm_exp,Complex.norm_exp,upper]
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) (mul_le_mul hf
    (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hc) (by positivity) (by positivity)
  · apply (Complex.re_le_norm _).trans
    rw [norm_mul]
    gcongr
  apply (Complex.re_le_norm _).trans
  rw [norm_mul]
  exact mul_le_mul hb hk (norm_nonneg _) ((norm_nonneg _).trans hb)

end Outer
end DelayedHopf
