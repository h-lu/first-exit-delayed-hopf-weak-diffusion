module

public import HopfSolutions.Proof.RealSegment

/-! Identification on every real point from entry to the right boundary of the closed complex sector. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Iteration


open Contour
variable {a : Data} {η b e K M s : ℝ} {w : ℤ → ℝ} {u : Trace} {β : ℂ}

lemma real_int (ha : a.Valid) (hb : Apex a b) (he : e ≤ b) (hs : s ∈ Icc (-a.T) e)
    {g : ℂ → ℂ} (hg : Approximable (wedge a b e) g) (η : ℝ) (j : ℤ) :
    IntervalIntegrable (fun t : ℝ => kernel a η j s t*g t) volume (-a.T) s := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hs.1]
  have hh : Continuous (kernel a η j s) := by unfold kernel; fun_prop
  exact hh.continuousOn.mul (hg.continuousOn.comp Complex.continuous_ofReal.continuousOn
    (fun _ ht => real_mem ha hb he (Icc_subset_Icc_right hs.2 ht)))

lemma Fixed.axis (ha : a.Valid) (hη : 0 < η) (hb : Apex a b) (he : e ≤ b)
    (hw : Cells.Cover w K) (hm : 0 ≤ M) (hu : Controlled (wedge a b e) w M u)
    (h : Fixed (wedge a b e) a η β u) :
    Prefix a η β e (physical u) := by
  refine ⟨hu.cont ha hb he hw,fun s hs j => ?_⟩
  have hr := real_mem ha hb he hs
  have ht : fourierCoeff (physical u s) = u s := synth_coeff (hu.2.series hw hr)
  have hf := hu.1.reaction (compact ha hb e) (fun _ => wedge_reflect) hw hu.2 hm β j
  have hg : Approximable (wedge a b e) (drive0 a η j) := Approximable.const _
  have hε := Complex.ofReal_ne_zero.mpr (eps_pos hη).ne'
  have h₁ : Initial.exactMode a η s j = J a η j (drive0 a η j) s/(eps η:ℂ) := by
    rw [linear_identity hη,mul_div_cancel_left₀ _ hε]
  rw [ht,← h hr,picard,h₁,response,← add_div,integral_real ha hb he hg hs,
    integral_real ha hb he hf hs,
    ← intervalIntegral.integral_add (real_int ha hb he hs hg η j) (real_int ha hb he hs hf η j),
    ← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro t ht'
  rw [uIcc_of_le hs.1] at ht'
  have ht'' := real_mem ha hb he (Icc_subset_Icc_right hs.2 ht')
  have hc := physical_cubic (s := t) (u := u) (hu.2.series hw ht'')
  change _ = kernel a η j s t *
    (β*fourierCoeff (cubicProfile (physical u t)) j + (η^2*fhat a j : ℝ)) / eps η
  simp only [hc,Cells.forcing,drive0]
  ring

lemma Fixed.match_real (ha : a.Valid) (hη : 0 < η) (hb : Apex a b)
    (he : e ≤ b) (ht : e ∈ a.window)
    (hw : Cells.Cover w K) (hm : 0 ≤ M) (hu : Controlled (wedge a b e) w M u)
    (h : Fixed (wedge a b e) a η β u) {v : Trajectory} (hv : Mild a η β v)
    (hs : s ∈ Icc (-a.T) e) : fourierCoeff (v s) = u s := by
  have hd := prefix_unique ha hη ht (prefix_mild ht hv) (h.axis ha hη hb he hw hm hu)
  rw [hd hs]
  exact synth_coeff (hu.2.series hw (real_mem ha hb he hs))


lemma Bound.real_norm (ha : a.Valid) (hb : Apex a b) (he : e ≤ b)
    (hw : Cells.Cover w K) (hm : 0 ≤ M) (hu : Bound (wedge a b e) w M u)
    {v : Trajectory} (hs : s ∈ Icc (-a.T) e) (h : fourierCoeff (v s) = u s) :
    ‖v s‖ ≤ M*K := by
  have ht := real_mem ha hb he hs
  rw [synth_recover h (hu.series hw ht)]
  refine ((synth_sum (hu.series hw ht)).norm_le_of_bounded (hw.sum.hasSum.mul_left M) ?_).trans
    (mul_le_mul_of_nonneg_left hw.mass hm)
  intro j
  rw [norm_smul,fourier_norm,mul_one]
  exact hu _ ht j

lemma EarlySolution.axis (ha : a.Valid) {C r : ℝ} (h : Early a η b e C)
    (hr : r ∈ Icc 0 (a.σ/2)) (he : e ≤ b) (ht : e ∈ a.window)
    (hu : EarlySolution a η b e r C β u) {v : Trajectory} (hv : Mild a η β v)
    (hs : s ∈ Icc (-a.T) e) :
    fourierCoeff (v s) = u s ∧ ‖v s‖ ≤ (size a C*(Cells.mix a+1)*Cells.alg)*η^2 := by
  have hm := size_pos a h.pos
  have hk := Cells.mix_pos a
  have hb := hu.ball.coarse ha h hr hm.le
  have hw := Cells.E_cover h.site hr.1
  have hd := hu.fixed.match_real ha h.small.1 h.apex he ht hw (by positivity)
    ⟨hu.reg,hb⟩ hv hs
  refine ⟨hd,(hb.real_norm ha h.apex he hw (by positivity) hs hd).trans_eq ?_⟩
  unfold Cells.alg
  ring

end Iteration
end DelayedHopf
