module

public import HopfSolutions.Proof.Hyperbolic

/-! The upper and lower branches are injective by the sign of the imaginary part of the derivative on chords. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Hyperbolic


lemma real_strict : StrictMonoOn (fun s : ℝ => Real.sinh s - s) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
    (Real.continuous_sinh.sub continuous_id').continuousOn
  intro s hs
  rw [interior_Ici] at hs
  rw [((Real.hasDerivAt_sinh s).sub (hasDerivAt_id' s)).deriv]
  exact sub_pos.mpr (Real.one_lt_cosh.mpr (ne_of_gt hs))

def line (z w : ℂ) (t : ℝ) := z + (t:ℂ) * (w-z)
def checkLine (z w : ℂ) (t : ℝ) := (f (line z w t) / (w-z)).im

lemma line_deriv {z w : ℂ} (hne : w ≠ z) (t : ℝ) :
    HasDerivAt (checkLine z w) (Complex.cosh (line z w t)-1).im t := by
  have hg : HasDerivAt (fun u => z + u*(w-z)) (w-z) (t:ℂ) := by
    simpa using (((hasDerivAt_id' (t:ℂ)).mul_const (w-z)).const_add z)
  have hd := (((deriv (line z w t)).hasDerivAt.comp (t:ℂ) hg).div_const (w-z)).comp_ofReal
  rw [mul_div_cancel_right₀ _ (sub_ne_zero.mpr hne)] at hd
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd

lemma line_positive {z w : ℂ} (hz : z ∈ U) (hw : w ∈ U)
    (hy : 0 < z.im) (hv : 0 < w.im) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    0 < (Complex.cosh (line z w t) - 1).im := by
  rw [slope_im]
  have aux {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < a+t*(b-a) := by
    linarith [mul_pos (sub_pos.mpr ht.2) ha,mul_pos ht.1 hb]
  have hu : (line z w t).re = z.re+t*(w.re-z.re) := by simp [line]
  have hm : (line z w t).im = z.im+t*(w.im-z.im) := by simp [line]
  rw [hu,hm]
  apply mul_pos (Real.sinh_pos_iff.mpr (aux hz.1 hw.1))
  apply Real.sin_pos_of_pos_of_lt_pi (aux hy hv)
  have ha := sub_pos.mpr ((le_abs_self z.im).trans_lt hz.2.1)
  have hb := sub_pos.mpr ((le_abs_self w.im).trans_lt hw.2.1)
  linarith [aux ha hb]

lemma upper_injective {z w : ℂ} (hz : z ∈ U) (hw : w ∈ U)
    (hz' : 0 < (f z).im) (hw' : 0 < (f w).im) (he : f z = f w) : z = w := by
  rw [f_im] at hz' hw'
  have hy := pos_of_mul_pos_left hz' (sub_nonneg.mpr hz.2.2.le)
  have hv := pos_of_mul_pos_left hw' (sub_nonneg.mpr hw.2.2.le)
  by_contra hne
  have hf := line_deriv (Ne.symm hne)
  obtain ⟨t,ht,h⟩ := exists_hasDerivAt_eq_slope (checkLine z w)
    (fun t => (Complex.cosh (line z w t)-1).im) zero_lt_one
    (fun s _ => (hf s).continuousAt.continuousWithinAt) (fun t _ => hf t)
  have hz₀ : checkLine z w 1 = checkLine z w 0 := by simp [checkLine,line,he]
  rw [hz₀,sub_self,zero_div] at h
  exact (line_positive hz hw hy hv ht).ne' h

lemma injective : InjOn f U := by
  intro z hz w hw he
  rcases lt_trichotomy 0 (f z).im with h|h|h
  · exact upper_injective hz hw h (he ▸ h) he
  · have aux {u : ℂ} (hu : u ∈ U) (h0 : 0 = (f u).im) : u.im = 0 := by
      rw [f_im] at h0
      exact (mul_eq_zero.mp h0.symm).resolve_right (sub_pos.mpr hu.2.2).ne'
    have hy := aux hz h
    have hv := aux hw (he ▸ h)
    have hre := congrArg Complex.re he
    rw [f_re,f_re,hy,hv,Real.cos_zero,mul_one,mul_one] at hre
    exact Complex.ext (real_strict.injOn hz.1.le hw.1.le hre) (hy.trans hv.symm)
  · have hv : (f w).im < 0 := he ▸ h
    apply (starRingEnd ℂ).injective
    exact upper_injective (conj_mem hz) (conj_mem hw) (by simp [f_conj,h])
      (by simp [f_conj,hv]) (by simp only [f_conj,he])

end Hyperbolic
end DelayedHopf
