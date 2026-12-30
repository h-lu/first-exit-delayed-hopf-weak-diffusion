module

public import HopfSolutions.Proof.Synthesis

/-! Fiber summation for Mathlib's discrete additive convolution and the physical Fourier product. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Wiener


def total (p : ℤ × ℤ) : ℤ := p.1+p.2
abbrev Fiber (n : ℤ) := ↥(total ⁻¹' {n})

lemma fiber_sum {n : ℤ} (p : Fiber n) : p.val.1+p.val.2 = n := p.property

def major (g h : ℤ → ℝ) (n : ℤ) := ∑' p : Fiber n, g p.val.1 * h p.val.2

lemma conv_fiber (f g : ℤ → ℂ) (n : ℤ) :
    conv f g n = ∑' p : Fiber n, f p.val.1 * g p.val.2 := by
  have e : DiscreteConvolution.addFiber n = total ⁻¹' {n} := by
    ext p
    exact DiscreteConvolution.mem_addFiber
  rw [conv,DiscreteConvolution.addRingConvolution_apply,e]

variable {f g : ℤ → ℂ} {b c w : ℤ → ℝ}

lemma prod_summable (hf : Summable f) (hg : Summable g) :
    Summable (fun p : ℤ × ℤ => f p.1 * g p.2) :=
  Summable.of_norm (hf.norm.mul_norm hg.norm)

lemma conv_summable (hf : Summable f) (hg : Summable g) : Summable (conv f g) := by
  simpa only [funext (conv_fiber f g)] using
    ((prod_summable hf hg).hasSum.tsum_fiberwise total).summable

lemma major_sum (hb : Summable b) (hc : Summable c) (hb' : 0 ≤ b) (hc' : 0 ≤ c) :
    HasSum (major b c) ((∑' j,b j) * ∑' j,c j) :=
  (hb.hasSum.mul hc.hasSum (hb.mul_of_nonneg hc hb' hc')).tsum_fiberwise total

lemma conv_major (hf : Summable f) (hg : Summable g)
    (hb : Summable b) (hc : Summable c) (hw : ∀ i, 0 ≤ w i)
    (hm : ∀ i j, w (i+j) ≤ w i * w j)
    (hf' : ∀ i, w i * ‖f i‖ ≤ b i)
    (hg' : ∀ i, w i * ‖g i‖ ≤ c i) (n : ℤ) :
    w n * ‖conv f g n‖ ≤ major b c n := by
  have hb0 : 0 ≤ b := fun i => (mul_nonneg (hw i) (norm_nonneg _)).trans (hf' i)
  have hc0 : 0 ≤ c := fun i => (mul_nonneg (hw i) (norm_nonneg _)).trans (hg' i)
  have ht : Summable (fun p : Fiber n => ‖f p.val.1 * g p.val.2‖) :=
    (prod_summable hf hg).norm.subtype _
  rw [conv_fiber]
  refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm ht) (hw n)).trans ?_
  rw [← tsum_mul_left]
  refine (ht.mul_left (w n)).tsum_le_tsum ?_ ((hb.mul_of_nonneg hc hb0 hc0).subtype _)
  intro p
  rw [norm_mul]
  calc
    _ ≤ (w p.val.1 * w p.val.2) * (‖f p.val.1‖ * ‖g p.val.2‖) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (congrArg w (fiber_sum p).symm).le.trans (hm _ _)
    _ ≤ _ := by
      rw [mul_mul_mul_comm]
      exact mul_le_mul (hf' _) (hg' _) (mul_nonneg (hw _) (norm_nonneg _)) (hb0 _)

lemma coeff_mul {u v : Profile} (hu : Summable (fourierCoeff u))
    (hv : Summable (fourierCoeff v)) :
    fourierCoeff (u*v) = conv (fourierCoeff u) (fourierCoeff v) := by
  apply fourierCoeff_eq_of_hasSum
  intro X
  have hh := (ContinuousMap.hasSum_apply (hasSum_fourier_series_of_summable hu) X)
  have hk := (ContinuousMap.hasSum_apply (hasSum_fourier_series_of_summable hv) X)
  change HasSum (fun j => fourierCoeff u j * fourier j X) (u X) at hh
  change HasSum (fun j => fourierCoeff v j * fourier j X) (v X) at hk
  have hp := (hh.mul hk (prod_summable hh.summable hk.summable)).tsum_fiberwise total
  refine hp.congr_fun fun n => ?_
  rw [conv_fiber,smul_eq_mul,← tsum_mul_left]
  apply tsum_congr
  intro p
  have he : fourier n X = fourier p.val.1 X * fourier p.val.2 X :=
    (congrArg (fun i => fourier i X) (fiber_sum p).symm).trans fourier_add
  simp only [he]
  ring


lemma coeff_star (u : Profile) (j : ℤ) :
    fourierCoeff (star u) j = conj (fourierCoeff u (-j)) := by
  rw [fourierCoeff,fourierCoeff,← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  change fourier (-j) X * conj (u X) = conj (fourier (- -j) X * u X)
  rw [neg_neg,fourier_neg,map_mul]

lemma cubic_eq (u : Profile) : cubicProfile u = (u*star u)*u := by
  ext1 X
  change (‖u X‖ ^ 2:ℝ) • u X = u X * conj (u X) * u X
  rw [Complex.real_smul,mul_assoc,← mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq]

end Wiener
end DelayedHopf
