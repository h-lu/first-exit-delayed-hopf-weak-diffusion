module

public import HopfSolutions.Proof.LapOperations

/-! Uniqueness at every positive point and multiplication by a fixed scalar. -/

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

lemma Pair.smul (hf : Pair k f F) (c : ℂ) :
    Pair k (fun x => c • f x) (fun z => c • F z) := by
  refine ⟨fun _ hx => by rw [hf.support hx,smul_zero],continuousOn_const.smul hf.cont,
    fun γ hγ => ?_,fun z hz => ?_⟩
  · unfold damp
    simp_rw [smul_comm (Real.exp _) c]
    exact (hf.int hγ).smul _
  rw [← hf.eq hz,transform,transform,← integral_smul]
  simp_rw [damped,smul_comm _ c]

lemma Pair.congr {A : ℂ → E} (hf : Pair k f F) (he : ∀ z : ℂ, k < z.re → F z = A z) :
    Pair k f A :=
  ⟨hf.support,hf.cont,hf.int,fun z hz => (hf.eq hz).trans (he z hz)⟩

variable [CompleteSpace E]

lemma Pair.zero (hf : Pair k f F) (he : ∀ z : ℂ, k < z.re → F z = 0)
    (hx : 0 < x) : f x = 0 := by
  obtain ⟨γ,hγ⟩ := exists_gt k
  have hu : 𝓕 (damp γ f) = 0 := by
    funext v
    have ht := hγ.trans_eq (vert_re γ (2*π*v)).symm
    rw [fourier_transform,hf.eq ht,he _ ht,Pi.zero_apply]
  have hi : Integrable (𝓕 (damp γ f)) := by rw [hu]; exact integrable_zero ..
  have hc : ContinuousAt (damp γ f) x :=
    (show Continuous (fun x : ℝ => Real.exp (-(γ*x))) by fun_prop).continuousAt.smul
      (hf.cont.continuousAt (Ioi_mem_nhds hx))
  have hw := (hf.int hγ).fourierInv_fourier_eq hi hc
  rw [hu,Real.fourierInv_eq,damp] at hw
  simpa [smul_eq_zero,(Real.exp_pos _).ne'] using hw.symm

lemma Pair.unique {g : ℝ → E} {A : ℂ → E} (hf : Pair k f F) (hg : Pair k g A)
    (he : ∀ z : ℂ, k < z.re → F z = A z) (hx : 0 < x) : f x = g x :=
  sub_eq_zero.mp ((hf.sub hg).zero (fun z hz => sub_eq_zero.mpr (he z hz)) hx)

end Bromwich
end DelayedHopf
