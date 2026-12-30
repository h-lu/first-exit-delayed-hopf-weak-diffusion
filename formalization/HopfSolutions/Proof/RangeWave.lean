module

public import HopfSolutions.Proof.RangeEarly

/-! Spatial spectrum of both incident carriers for a general phase bound. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace DiskFlow


open Carrier Initial
variable {a : Data} {η h k K B D χ H : ℝ} {t : ℂ}

variable (b : Buffer a η h k K B D)
include b

lemma Buffer.pointwise_range (ha : a.Valid) (hc : |χ| ≤ H)
    (ht : t.re ≤ tStar a η-h) (i : Side) (z : ℂ) (hz : ‖z‖ ≤ k) (X : Space) :
    ‖field a η χ i t z X‖ ≤ waveSize K ((1+H)*B) D * Initial.size a t ∧
    ‖field a η χ i t z X - shiftedFree a η i t z X‖ ≤
      ((1+H)*corrSize a K ((1+H)*B) D) * Initial.size a t * Real.exp (2*a.M*t.re) := by
  let w := beta χ * integral (datum a η X z) (productTime a t) i
  have hs := b.safe X z hz t ht
  have hD := b.margin
  have hK := b.size
  have hM := ha.M_pos
  have hn := size_pos a t
  have hp : 0 < 1+H := by linarith [abs_nonneg χ]
  have he : ‖w‖ ≤ (2*(1+H)) * (‖productTime a t‖ * (3*D⁻¹)) := by
    unfold w
    rw [norm_mul]
    exact mul_le_mul (by simpa using Iteration.beta_range hc) (hs.norm hD i) (norm_nonneg _) (by positivity)
  have ht' : Real.exp ‖w‖ ≤ Real.exp (2*(((1+H)*B)*(3*D⁻¹))) :=
    Real.exp_le_exp.mpr (he.trans (by rw [show 2*(((1+H)*B)*(3*D⁻¹))=2*(1+H)*(B*(3*D⁻¹)) by ring]; gcongr; exact hs.1))
  have hu : ‖Complex.exp (a.lam*t) * feed a η X z i‖ ≤ Initial.size a t * K := by
    rw [norm_mul,Complex.norm_exp]
    exact mul_le_mul_of_nonneg_left (b.feed_cap X z hz i) hn.le
  rw [field,factor,shiftedFree,← mul_assoc,← mul_sub_one]
  constructor
  · rw [norm_mul]
    exact (mul_le_mul hu ((Complex.norm_exp _).le.trans
      ((Real.exp_le_exp.mpr (Complex.re_le_norm w)).trans ht')) (norm_nonneg _) (by positivity)).trans_eq
        (by unfold waveSize; ring)
  rw [norm_mul]
  have hw := (exp_diff w).trans (mul_le_mul (mul_le_mul_of_nonneg_left he zero_le_two)
    ht' (Real.exp_pos _).le (by positivity))
  apply (mul_le_mul hu hw (norm_nonneg _) (by positivity)).trans_eq
  rw [norm_time ha,r,corrSize,waveSize]
  ring


lemma Buffer.spectrum_range (ha : a.Valid) (hc : |χ| ≤ H)
    (ht : t.re ≤ tStar a η-h) (i : Side) (m : ℤ) :
    ‖fourierCoeff (wave a η χ i t) m‖ ≤ waveSize K ((1+H)*B) D * Initial.size a t * decay (k/2) m ∧
    ‖fourierCoeff (excess a η χ i t) m‖ ≤
      ((1+H)*corrSize a K ((1+H)*B) D) * Initial.size a t * Real.exp (2*a.M*t.re) * decay (k/2) m := by
  have hh := b.translations ht χ i
  have he := b.pointwise_range ha hc ht i
  refine ⟨?_,?_⟩
  · rw [b.wave_eq ht]
    exact fourier_decay b.radius hh (fun z hz X => (he z hz X).1) m
  have ht' := fourier_decay b.radius (hh.sub (translates_free a η i t k))
    (fun z hz X => (he z hz X).2) m
  rw [← b.wave_eq ht,shifted_zero] at ht'
  exact ht'

lemma Buffer.analytic_range (ha : a.Valid) (hc : |χ| ≤ H) (i) :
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
    ((decay_sum (half_pos b.radius)).mul_left (waveSize K ((1+H)*B) D*M)) ?_ _ (Metric.mem_ball_self hr)
  intro z hz m
  have hz' := Metric.ball_subset_closedBall hz
  have hh := hM z hz'
  rw [Real.norm_of_nonneg (size_pos _ _).le] at hh
  exact (b.spectrum_range ha hc (hu z hz') i m).1.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh
      (waveSize_pos b.size ((1+H)*B) D).le) (decay_pos _ _).le)

end DiskFlow
end DelayedHopf
