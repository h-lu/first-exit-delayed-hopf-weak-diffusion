module

public import HopfSolutions.Proof.LapFourier

/-! An inverse pair on a right half-plane and its reconstruction from admissible data. -/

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

open scoped FourierTransform

structure Pair (k : ℝ) (f : ℝ → E) (F : ℂ → E) : Prop where
  support : ∀ ⦃x⦄, x < 0 → f x = 0
  cont : ContinuousOn f (Ioi 0)
  int : ∀ ⦃γ⦄, k < γ → Integrable (damp γ f)
  eq : ∀ ⦃z : ℂ⦄, k < z.re → transform f z = F z

lemma Admissible.damp_int (hF : Admissible k B F) (hg : k < γ) :
    Integrable (damp γ (recover k F)) := by
  obtain ⟨α,ha,hα⟩ := exists_between hg
  have hp := hF.edge.trans ha
  let C := 1/(2*π)*(verticalCost B/α^(3/8:ℝ))
  have hc := verticalCost_nn hF.bound
  have hn : 0 ≤ C := by unfold C; positivity
  have ht : Integrable (fun x => Real.exp ((α-γ)*x)*C) (volume.restrict (Ioi 0)) :=
    (integrableOn_exp_mul_Ioi (sub_neg.mpr hα) 0).mul_const C
  apply (integrable_indicator_iff measurableSet_Ioi |>.mpr ht).mono'
  · exact (show Continuous (damp γ (recover k F)) from
      (show Continuous (fun x : ℝ => Real.exp (-(γ*x))) by fun_prop).smul
        hF.recover_cont).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  rw [damp]
  by_cases hx : x ∈ Ioi (0:ℝ)
  · rw [indicator_of_mem hx,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,
      sub_mul,Real.exp_sub]
    apply (mul_le_mul_of_nonneg_left (hF.recover_le ha x) (Real.exp_pos _).le).trans_eq
    rw [Real.exp_neg]
    unfold C
    ring
  rw [indicator_of_notMem hx,hF.support (not_lt.mp hx),smul_zero,norm_zero]

variable [CompleteSpace E]

theorem Admissible.pair (hF : Admissible k B F) : Pair k (recover k F) F := by
  refine ⟨fun _ hx => hF.support hx.le,hF.recover_cont.continuousOn,
    fun _ hg => hF.damp_int hg,?_⟩
  intro z hz
  have he := hF.damp_int hz
  rw [hF.damp_eq hz] at he
  have hc : Continuous (samples F z.re) :=
    (hF.regular hz).comp (show Continuous (fun v : ℝ => 2*π*v) by fun_prop)
  have hi : Integrable (𝓕 (samples F z.re)) := by
    simpa only [Real.fourierInv_eq_fourier_neg,neg_neg] using he.comp_neg
  have hu := (hF.samples_int hz).fourier_fourierInv_eq hi
    (hc.continuousAt (x := z.im/(2*π)))
  rw [← hF.damp_eq hz,fourier_transform,samples,mul_div_cancel₀ _ (by positivity : 2*π ≠ 0),
    show vertical z.re z.im = z from Complex.ext (vert_re ..) (vert_im ..)] at hu
  exact hu

end Bromwich
end DelayedHopf
