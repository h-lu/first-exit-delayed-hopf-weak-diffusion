module

public import HopfSolutions.Proof.WaveSpectrum
public import HopfSolutions.Proof.Synthesis

/-! Analyticity in the profile norm and uniform approximation of coefficients on closed time sets. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace DiskFlow


open Carrier Initial

variable {a : Data} {η h k K B D χ : ℝ} {t : ℂ} {A : Waves}

def half (a : Data) (η h : ℝ) := {t : ℂ | t.re < tStar a η-h}

lemma half_open (a : Data) (η h : ℝ) : IsOpen (half a η h) :=
  isOpen_lt Complex.continuous_re continuous_const

lemma analytic_profiles {S : Set ℂ} (hs : IsOpen S)
    {u : ℂ → Profile} (ha : ∀ m, AnalyticOnNhd ℂ (fun z => fourierCoeff (u z) m) S)
    {w : ℤ → ℝ} (hw : Summable w) (hh : ∀ z ∈ S, ∀ m, ‖fourierCoeff (u z) m‖ ≤ w m) :
    AnalyticOnNhd ℂ u S := by
  let f (m : ℤ) (z : ℂ) : Profile := fourierCoeff (u z) m • fourier m
  have hm (m) : DifferentiableOn ℂ (f m) S :=
    (ha m).differentiableOn.smul_const _
  have hu (z) (hz : z ∈ S) : ∑' m, f m z = u z :=
    (hasSum_fourier_series_of_summable (hw.of_norm_bounded (hh z hz))).tsum_eq
  have ht : TendstoUniformlyOn (fun I : Finset ℤ => fun z => ∑ m ∈ I, f m z) u atTop S := by
    apply (tendstoUniformlyOn_tsum (f := f) (s := S) hw ?_).congr_right hu
    intro m z hz
    simpa only [f,norm_smul,fourier_norm,mul_one] using hh z hz m
  apply DifferentiableOn.analyticOnNhd _ hs
  apply ht.tendstoLocallyUniformlyOn.differentiableOn _ hs
  refine Eventually.of_forall fun I => ?_
  simpa only [← Finset.sum_apply] using
    (DifferentiableOn.sum (A := f) (u := I) fun m _ => hm m)

variable (b : Buffer a η h k K B D)
include b

lemma Buffer.coeff_approx {S : Set ℂ} (hS : IsCompact S) {v : ℂ → ℂ}
    (hv : Approximable S v) (ht : ∀ z ∈ S, (v z).re ≤ tStar a η-h)
    (χ : ℝ) (i : Side) (m : ℤ) :
    Approximable S (fun z => fourierCoeff (wave a η χ i (v z)) m) := by
  have hz : ‖(0:ℂ)‖ ≤ k := by simpa using b.radius.le
  have hv' := continuousOn_iff_continuous_domRestrict.mp hv.continuousOn
  have hc : Continuous fun p : Space × S => field a η χ i (v p.2) 0 p.1 :=
    b.joint continuous_fst (hv'.comp continuous_snd) continuous_const
      (fun _ => hz) (fun y => ht _ y.2.property) χ i
  have he (X : Space) : Approximable S fun z => field a η χ i (v z) 0 X := by
    have hw := regular_integral hS (u := fun _ => datum a η X 0)
      (fun _ => Approximable.const _) (hv.post (product_entire a) hS)
      b.margin (fun z hs => b.safe X 0 hz (v z) (ht z hs)) i
    have hf : Differentiable ℂ fun z => Complex.exp (a.lam*z) := by fun_prop
    exact (hv.post hf hS).mul ((Approximable.const _).mul
      (((Approximable.const (beta χ)).mul hw hS).post Complex.differentiable_exp hS) hS) hS
  apply (approx_fourier hS (u := fun z => field a η χ i (v z) 0) hc he m).congr
  intro z hs
  dsimp only
  rw [b.wave_eq (ht z hs)]

lemma Buffer.excess_approx {S : Set ℂ} (hS : IsCompact S) {v : ℂ → ℂ}
    (hv : Approximable S v) (ht : ∀ z ∈ S, (v z).re ≤ tStar a η-h)
    (χ : ℝ) (i : Side) (m : ℤ) :
    Approximable S (fun z => fourierCoeff (excess a η χ i (v z)) m) := by
  have hf : Differentiable ℂ fun z => -coeff m (free a η i z) :=
    ((coeff m).differentiable.comp (free_entire a η i)).neg
  apply ((b.coeff_approx hS hv ht χ i m).add (hv.post hf hS)).congr
  intro z _
  dsimp only
  rw [excess,← coeff_apply,← coeff_apply,map_sub]
  rfl

lemma Buffer.analytic (ha : a.Valid) (hc : |χ| ≤ 1) (i) :
    AnalyticOnNhd ℂ (wave a η χ i) (half a η h) := by
  intro t ht
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((half_open a η h).mem_nhds ht)
  have hu (z) (hz : z ∈ Metric.closedBall t r) : z.re ≤ tStar a η-h :=
    le_of_lt (hs hz)
  have hg (m) : AnalyticOnNhd ℂ
      (fun z => fourierCoeff (wave a η χ i z) m) (Metric.ball t r) :=
    (b.coeff_approx (isCompact_closedBall t r) (Approximable.of_entire differentiable_id)
      hu χ i m).analytic Metric.isOpen_ball Metric.ball_subset_closedBall
  obtain ⟨M,hM⟩ := (isCompact_closedBall t r).exists_bound_of_continuousOn
    (show ContinuousOn (Initial.size a) _ by unfold Initial.size; fun_prop)
  refine analytic_profiles Metric.isOpen_ball hg
    ((decay_sum (half_pos b.radius)).mul_left (waveSize K B D*M)) ?_ _ (Metric.mem_ball_self hr)
  intro z hz m
  have hz' := Metric.ball_subset_closedBall hz
  have hh := hM z hz'
  rw [Real.norm_of_nonneg (size_pos _ _).le] at hh
  exact (b.spectrum ha hc (hu z hz') i m).1.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh
      (waveSize_pos b.size B D).le) (decay_pos _ _).le)

end DiskFlow
end DelayedHopf
