module

public import HopfSolutions.Proof.BeforeCut

/-! Exponential Fourier estimates for both carriers and the full nonlinear correction, including the tails. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace DiskFlow


open Carrier Initial

variable {a : Data} {η h k K B D χ : ℝ} {t : ℂ}

lemma beta_le (hc : |χ| ≤ 1) : ‖beta χ‖ ≤ 2 := by
  apply (norm_add_le (1:ℂ) (Complex.I*χ)).trans
  rw [norm_mul,norm_one,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  linarith

def waveSize (K B D : ℝ) := K*Real.exp (2*(B*(3*D⁻¹)))
def corrSize (a : Data) (K B D : ℝ) := waveSize K B D * 12 * D⁻¹ / (2*a.M)

lemma waveSize_pos (hK : 0 < K) (B D : ℝ) : 0 < waveSize K B D := by
  unfold waveSize
  positivity

lemma corrSize_pos (ha : a.Valid) (hK : 0 < K) (hD : 0 < D) (B : ℝ) :
    0 < corrSize a K B D := by
  have := ha.M_pos
  have := waveSize_pos hK B D
  unfold corrSize
  positivity

def excess (a : Data) (η χ : ℝ) (i : Side) (t : ℂ) := wave a η χ i t - free a η i t

def shiftedFree (a : Data) (η : ℝ) (i : Side) (t z : ℂ) (X : Space) :=
  Complex.exp (a.lam*t) * feed a η X z i

lemma translates_free (a : Data) (η : ℝ) (i : Side) (t : ℂ) (k : ℝ) :
    Translates k (shiftedFree a η i t) := by
  refine ⟨continuous_const.mul ((continuous_apply i).comp ((cont_feed a η).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))),
    fun X => Approximable.of_entire ((differentiable_const _).mul (analytic_feed a η X i)),
    fun x X => ?_⟩
  rw [shiftedFree,shiftedFree,feed_real,feed_zero]

lemma Translates.sub {u v : ℂ → Space → ℂ} (hu : Translates k u) (hv : Translates k v) :
    Translates k (fun z X => u z X - v z X) := by
  refine ⟨hu.1.sub hv.1,fun X => ?_,fun x X => by dsimp only; rw [hu.2.2,hv.2.2]⟩
  exact (hu.2.1 X).add ((hv.2.1 X).post (differentiable_id.neg)
    (isCompact_closedBall ..))

lemma shifted_zero (a : Data) (η : ℝ) (i : Side) (t : ℂ) :
    shiftedFree a η i t 0 = ⇑(free a η i t) := by
  ext1 X
  rw [shiftedFree,feed_zero]
  rfl

variable (b : Buffer a η h k K B D)
include b

lemma Buffer.pointwise (ha : a.Valid) (hc : |χ| ≤ 1)
    (ht : t.re ≤ tStar a η-h) (i : Side) (z : ℂ) (hz : ‖z‖ ≤ k) (X : Space) :
    ‖field a η χ i t z X‖ ≤ waveSize K B D * Initial.size a t ∧
    ‖field a η χ i t z X - shiftedFree a η i t z X‖ ≤
      corrSize a K B D * Initial.size a t * Real.exp (2*a.M*t.re) := by
  let w := beta χ * integral (datum a η X z) (productTime a t) i
  have hs := b.safe X z hz t ht
  have hD := b.margin
  have hK := b.size
  have hM := ha.M_pos
  have hn := size_pos a t
  have he : ‖w‖ ≤ 2 * (‖productTime a t‖ * (3*D⁻¹)) := by
    unfold w
    rw [norm_mul]
    exact mul_le_mul (beta_le hc) (hs.norm hD i) (norm_nonneg _) zero_le_two
  have ht' : Real.exp ‖w‖ ≤ Real.exp (2*(B*(3*D⁻¹))) :=
    Real.exp_le_exp.mpr (he.trans (by gcongr; exact hs.1))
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


lemma Buffer.spectrum (ha : a.Valid) (hc : |χ| ≤ 1)
    (ht : t.re ≤ tStar a η-h) (i : Side) (m : ℤ) :
    ‖fourierCoeff (wave a η χ i t) m‖ ≤ waveSize K B D * Initial.size a t * decay (k/2) m ∧
    ‖fourierCoeff (excess a η χ i t) m‖ ≤
      corrSize a K B D * Initial.size a t * Real.exp (2*a.M*t.re) * decay (k/2) m := by
  have hh := b.translations ht χ i
  have he := b.pointwise ha hc ht i
  refine ⟨?_,?_⟩
  · rw [b.wave_eq ht]
    exact fourier_decay b.radius hh (fun z hz X => (he z hz X).1) m
  have ht' := fourier_decay b.radius (hh.sub (translates_free a η i t k))
    (fun z hz X => (he z hz X).2) m
  rw [← b.wave_eq ht,shifted_zero] at ht'
  exact ht'

end DiskFlow
end DelayedHopf
