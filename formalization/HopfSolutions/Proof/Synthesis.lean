module

public import HopfSolutions.Proof.Duhamel
public import Mathlib.Analysis.Calculus.SmoothSeries

/-! Reconstruction of the circle profile with two classical space derivatives and a norm time derivative. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf


def synth (c : ℤ → ℂ) : Profile := ∑' j, c j • fourier j

def grad (c : ℤ → ℂ) (j : ℤ) := Complex.I * j * c j

variable {c : ℤ → ℂ}

lemma synth_sum (hc : Summable c) :
    HasSum (fun j => c j • fourier j) (synth c) := by
  apply Summable.hasSum
  exact hc.norm.of_norm_bounded fun j => by simp [norm_smul, fourier_norm]

lemma synth_point (hc : Summable c) (X : Space) :
    HasSum (fun j => c j * fourier j X) (synth c X) :=
  ContinuousMap.hasSum_apply (synth_sum hc) X

lemma synth_coeff (hc : Summable c) : fourierCoeff (synth c) = c :=
  fourierCoeff_eq_of_hasSum fun X => (synth_point hc X).congr_fun fun _ => mul_comm _ _

lemma synth_recover {u : Profile} (hu : fourierCoeff u = c) (hc : Summable c) :
    u = synth c := by
  subst c
  exact (hasSum_fourier_series_of_summable hc).unique (synth_sum hc)

lemma synth_derive (hc : Summable c) (hd : Summable (grad c)) (x : ℝ) :
    HasDerivAt (fun y : ℝ => synth c y) (synth (grad c) x) x := by
  let g (j : ℤ) (x : ℝ) := c j * fourier j (x : Space)
  let g' (j : ℤ) (x : ℝ) := grad c j * fourier j (x : Space)
  have h (j : ℤ) (y : ℝ) : HasDerivAt (g j) (g' j y) y := by
    convert (character_deriv j y).const_mul (c j) using 1
    dsimp [g', grad]
    ring
  have h' (j : ℤ) (y : ℝ) : ‖g' j y‖ ≤ ‖grad c j‖ := by simp only [g', norm_mul, norm_wave, mul_one, le_refl]
  have e := hasDerivAt_tsum (g := g) (g' := g') (y₀ := 0)
    hd.norm h h' (synth_point hc ((0 : ℝ) : Space)).summable x
  exact (show HasDerivAt _ (synth (grad c) x) x by
    simpa only [g', (synth_point hd x).tsum_eq] using e).congr_of_eventuallyEq
      (Eventually.of_forall fun y => (synth_point hc y).tsum_eq.symm)

lemma synth_smooth (hc : Summable c) (hd : Summable (grad c)) (he : Summable (grad (grad c))) :
    ContDiff ℝ 2 (fun x : ℝ => synth c x) ∧
      iteratedDeriv 2 (fun x : ℝ => synth c x) = fun x : ℝ => synth (grad (grad c)) x := by
  have d := funext fun x => (synth_derive hc hd x).deriv
  have e := funext fun x => (synth_derive hd he x).deriv
  constructor
  · apply (contDiff_succ_iff_deriv (n := 1)).mpr
    refine ⟨fun x => (synth_derive hc hd x).differentiableAt, by simp, ?_⟩
    rw [d, contDiff_one_iff_deriv, e]
    exact ⟨fun x => (synth_derive hd he x).differentiableAt,
      (synth (grad (grad c))).continuous.comp (AddCircle.continuous_mk' _)⟩
  · rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, d, e]

lemma grad_two (c : ℤ → ℂ) (j : ℤ) : grad (grad c) j = -(j : ℂ) ^ 2 * c j := by
  unfold grad
  ring_nf
  simp [Complex.I_sq]

@[simp] lemma grad_norm (c : ℤ → ℂ) (j : ℤ) : ‖grad c j‖ = |(j : ℝ)| * ‖c j‖ := by
  simp [grad, Complex.norm_intCast]

lemma synth_time {f d : ℝ → ℤ → ℂ} {r : ℤ → ℝ} {l u t : ℝ}
    (ht : t ∈ Ioo l u) (hf : Summable (f t)) (hr : Summable r)
    (hd : ∀ j, ∀ s ∈ Ioo l u, HasDerivAt (fun x => f x j) (d s j) s)
    (hb : ∀ j, ∀ s ∈ Ioo l u, ‖d s j‖ ≤ r j) :
    HasDerivAt (fun x => synth (f x)) (synth (d t)) t := by
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun j s => f s j • (fourier j : Profile))
    (g' := fun j s => d s j • (fourier j : Profile))
    hr isOpen_Ioo isPreconnected_Ioo (fun j s h => (hd j s h).smul_const _) ?_
    ht (synth_sum hf).summable ht
  intro j s hs
  simpa only [norm_smul, fourier_norm, mul_one] using hb j s hs

lemma synth_cont {f : ℝ → ℤ → ℂ} {r : ℤ → ℝ} {I : Set ℝ}
    (hf : ∀ j, ContinuousOn (fun x => f x j) I) (hr : Summable r)
    (hb : ∀ j, ∀ s ∈ I, ‖f s j‖ ≤ r j) :
    ContinuousOn (fun x => synth (f x)) I := by
  refine continuousOn_tsum (f := fun j s => f s j • (fourier j : Profile))
    (fun j => (hf j).smul continuousOn_const) hr fun j s hs => ?_
  simp only [norm_smul, fourier_norm, mul_one]
  exact hb j s hs

end DelayedHopf
