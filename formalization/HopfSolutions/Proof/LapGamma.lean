module

public import HopfSolutions.Proof.LapProduct

/-! Gamma integrals for complex arguments by holomorphic continuation from positive real arguments. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Bromwich

open Emission

variable {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [NormedAddCommGroup G] [NormedSpace ℂ G]
variable [NormedAddCommGroup H] [NormedSpace ℂ H]
variable {a : Data} {b : Setup} {Y : Inner} {k x y t r s u v α γ δ ε B C K D M L : ℝ}
variable {z w c h : ℂ} {n : ℤ} {F : ℂ → E} {f : ℝ → E} {A : ℂ → Modes} {P Q : Spectrum}

def kernel (r : ℝ) : ℝ → ℂ :=
  (Ioi (0:ℝ)).indicator fun x => (↑(x^(r-1)):ℂ)

lemma kernel_pos (r : ℝ) (hx : 0 < x) : kernel r x = (↑(x^(r-1)):ℂ) :=
  indicator_of_mem hx _

lemma kernel_neg (r : ℝ) (hx : x ≤ 0) : kernel r x = 0 :=
  indicator_of_notMem (not_lt.mpr hx) _

lemma kernel_int (hr : 0 < r) (hg : 0 < γ) : Integrable (damp γ (kernel r)) := by
  have hu : IntegrableOn (fun x : ℝ => x^(r-1)*Real.exp (-(γ*x))) (Ioi 0) := by
    simpa only [Real.rpow_one,neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (show -1 < r-1 by linarith) one_pos hg
  have hi : IntegrableOn (fun x : ℝ => (↑(x^(r-1)*Real.exp (-(γ*x))):ℂ)) (Ioi 0) :=
    hu.ofReal
  refine (integrable_indicator_iff measurableSet_Ioi |>.mpr hi).congr (Eventually.of_forall ?_)
  intro x
  rcases lt_or_ge 0 x with hx | hx
  · rw [indicator_of_mem (show x ∈ Ioi (0:ℝ) from hx),damp,kernel_pos _ hx,
      Complex.ofReal_mul,Complex.real_smul,mul_comm]
  rw [indicator_of_notMem (show x ∉ Ioi (0:ℝ) from not_lt.mpr hx),damp,kernel_neg _ hx,smul_zero]

lemma kernel_basic (hr : 0 < r) : Pair 0 (kernel r) (transform (kernel r)) := by
  refine ⟨fun _ hx => kernel_neg _ hx.le,?_,fun _ hg => kernel_int hr hg,fun _ _ => rfl⟩
  refine ContinuousOn.congr (f := fun x : ℝ => (↑(x^(r-1)):ℂ)) ?_ (fun _ hx => kernel_pos _ hx)
  exact Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_id.rpow_const (fun x hx => Or.inl (ne_of_gt hx)))

lemma kernel_transform (r : ℝ) (z : ℂ) :
    transform (kernel r) z = ∫ x : ℝ in Ioi 0, (↑(x^(r-1)):ℂ)*Complex.exp (-(z*x)) := by
  rw [transform,← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0:ℝ))
    (fun x hx => by rw [damped,kernel_neg _ (not_lt.mp hx),smul_zero])]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro x hx
  rw [damped,kernel_pos _ hx,smul_eq_mul,mul_comm]

lemma kernel_real (hr : 0 < r) (hg : 0 < γ) :
    transform (kernel r) γ = ((γ:ℂ)^(r:ℂ))⁻¹ * Complex.Gamma r := by
  rw [kernel_transform,Complex.Gamma_ofReal,← Complex.ofReal_cpow hg.le]
  have hu := congrArg Complex.ofReal (Real.integral_rpow_mul_exp_neg_mul_Ioi hr hg)
  rw [one_div,Real.inv_rpow hg.le,Complex.ofReal_mul,Complex.ofReal_inv,← integral_complex_ofReal] at hu
  simpa only [Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg] using hu


theorem gamma_pair (hr : 0 < r) (hk : 0 ≤ k) :
    Pair k (kernel r) (fun z => (z^(r:ℂ))⁻¹ * Complex.Gamma r) := by
  have hb := kernel_basic hr
  let S := {w : ℂ | 0 < w.re}
  have ho : IsOpen S := isOpen_lt continuous_const Complex.continuous_re
  have hc : Convex ℝ S := convex_halfSpace_gt Complex.reLm.isLinear 0
  have hf : AnalyticOnNhd ℂ (transform (kernel r)) S :=
    DifferentiableOn.analyticOnNhd
      (fun _ hs => (hb.integral_D hs).2.differentiableAt.differentiableWithinAt) ho
  have hg : AnalyticOnNhd ℂ (fun z : ℂ => (z^(r:ℂ))⁻¹ * Complex.Gamma r) S := by
    apply DifferentiableOn.analyticOnNhd _ ho
    intro z hz
    have hn := right_ne (show 0 < z.re from hz)
    have he : z^(r:ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hn)
    have hd : DifferentiableAt ℂ (fun w : ℂ => w^(r:ℂ)) z :=
      (differentiableAt_id (𝕜 := ℂ)).cpow_const (Complex.mem_slitPlane_iff.mpr (Or.inl hz))
    exact ((hd.inv he).mul_const _).differentiableWithinAt
  have he := Theta.real_germ (x := 1) hf hg hc.isPreconnected
    (by simp [S]) ((lt_mem_nhds zero_lt_one).mono fun _ ht => kernel_real hr ht)
  exact ⟨hb.support,hb.cont,fun _ h => hb.int (hk.trans_lt h),
    fun _ hz => he (hk.trans_lt hz)⟩

end Bromwich
end DelayedHopf
