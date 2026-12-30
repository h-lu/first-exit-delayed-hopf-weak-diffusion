module

public import HopfSolutions.Proof.EvenIntDifference

/-! Gronwall uniqueness for the primitive equations below the pole. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace EvenIntegral

open Emission Bromwich EvenFlow

variable {a : Data} {b : Setup} {Y : Inner} {K x t v r B C L : ℝ} {z c w h k : ℂ} {n : ℤ}
variable {P Q R S D E U V : Spectrum} {A G H J : ℂ → Modes}

lemma homogeneous (s : System w 0 0 D P Q U V) (hw : ‖w‖ = 1)
    (hd : ∀ y ∈ Span, ‖D y‖ ≤ B) (hp : ∀ y ∈ Span, ‖P y‖ ≤ B)
    (hq : ∀ y ∈ Span, ‖Q y‖ ≤ B) (hx : x ∈ Interior) :
    (1-x)*total U V x ≤ (2*(1+B))*cumulative U V x := by
  have ht := Ioo_subset_Ico_self hx
  have hu := even_divisor norm_one ht (fun n ho => (s.parity x ht n ho).1) (s.plus _ hx)
  have hv := even_divisor hw ht (fun n ho => (s.parity x ht n ho).2) (s.minus _ hx)
  have he : cumulative V U x = cumulative U V x := by
    simp only [cumulative,total,add_comm]
  have hb := hv.trans (source_bound hd hq s.v s.u ht)
  rw [he] at hb
  unfold total
  linarith only [hu.trans (source_bound hd hp s.u s.v ht),hb]

lemma gronwall (hc : ContinuousOn (total U V) Below)
    (he : ∀ x ∈ Interior, (1-x)*total U V x ≤ L*cumulative U V x)
    (hx : x ∈ Below) : cumulative U V x ≤ 0 := by
  let M := L/(1-x)
  let F := fun t => Real.exp (-M*t)*cumulative U V t
  have ha : ContinuousOn (cumulative U V) (Icc 0 x) := by
    have hi := intervalIntegral.continuousOn_primitive_interval'
      (below_int hc hx) (a := 0) (by rw [uIcc_of_le hx.1]; exact ⟨le_rfl,hx.1⟩)
    rwa [uIcc_of_le hx.1] at hi
  have hf : ContinuousOn F (Icc 0 x) :=
    (show Continuous (fun t : ℝ => Real.exp (-M*t)) by clear hc ha; fun_prop).continuousOn.mul ha
  have hd (t : ℝ) (ht : t ∈ interior (Icc 0 x)) :
      DifferentiableAt ℝ F t ∧ deriv F t ≤ 0 := by
    rw [interior_Icc] at ht
    have h : t ∈ Interior := ⟨ht.1,ht.2.trans hx.2⟩
    have hm : HasDerivAt (cumulative U V) (total U V t) t := below_deriv hc h
    have hg : total U V t ≤ M*cumulative U V t := by
      rw [show M = L/(1-x) from rfl,div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hx.2),mul_comm]
      exact (mul_le_mul_of_nonneg_right (sub_le_sub_left ht.2.le 1)
        (add_nonneg (norm_nonneg (U t)) (norm_nonneg (V t)))).trans (he _ h)
    have hd' : HasDerivAt F (Real.exp (-M*t)*(total U V t-M*cumulative U V t)) t := by
      convert (((hasDerivAt_id' t).const_mul (-M)).exp.mul hm) using 1
      ring
    exact ⟨hd'.differentiableAt,hd'.deriv.trans_le
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hg))⟩
  have hm := antitoneOn_of_deriv_nonpos (convex_Icc 0 x) hf
    (fun t ht => (hd t ht).1.differentiableWithinAt) (fun t ht => (hd t ht).2)
  have ht := hm ⟨le_rfl,hx.1⟩ ⟨hx.1,le_rfl⟩ hx.1
  rw [show F 0 = 0 by simp [F,cumulative]] at ht
  exact nonpos_of_mul_nonpos_right ht (Real.exp_pos _)

lemma System.unique (s : System w h k D P Q U V) (t : System w h k D P Q R S)
    (hw : ‖w‖ = 1) (hd : ContinuousOn D Span) (hp : ContinuousOn P Span)
    (hq : ContinuousOn Q Span) (hx : x ∈ Interior) : U x = R x ∧ V x = S x := by
  obtain ⟨d,hd'⟩ := isCompact_Icc.exists_bound_of_continuousOn hd
  obtain ⟨p,hp'⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
  obtain ⟨q,hq'⟩ := isCompact_Icc.exists_bound_of_continuousOn hq
  let B := |d|+|p|+|q|
  have hb : 0 ≤ B := by unfold B; positivity
  have h₀ := s.sub t hd hp hq
  have he {r : ℝ} := homogeneous (x := r) (B := B) h₀ hw
    (fun y hy => (hd' y hy).trans (by unfold B; linarith [le_abs_self d,abs_nonneg p,abs_nonneg q]))
    (fun y hy => (hp' y hy).trans (by unfold B; linarith [le_abs_self p,abs_nonneg d,abs_nonneg q]))
    (fun y hy => (hq' y hy).trans (by unfold B; linarith [le_abs_self q,abs_nonneg p,abs_nonneg d]))
  have hg := gronwall (h₀.u.norm.add h₀.v.norm) (fun _ hy => he hy) (Ioo_subset_Ico_self hx)
  have ht := nonpos_of_mul_nonpos_right ((he hx).trans
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) hg)) (sub_pos.mpr hx.2)
  simp only [total,Pi.sub_apply] at ht
  exact ⟨sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [ht,norm_nonneg (V x-S x)])),
    sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [ht,norm_nonneg (U x-R x)]))⟩

end EvenIntegral
end DelayedHopf
