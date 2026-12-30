module

public import HopfSolutions.Proof.Cubic

/-! Controlling the imaginary parts on both lips of the cut to fix the logarithmic branch. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Hyperbolic

variable {b T : ℝ} {v z w : ℂ}

lemma exp_eq_small (he : Complex.exp z = Complex.exp w) (hs : |z.im - w.im| < 2*π) :
    z = w := by
  let d := (z-w)/2
  have hd : d.im = (z.im - w.im)/2 := by
    simp [d,div_eq_mul_inv,Complex.mul_im]
  have h : Complex.exp d = Complex.exp (-d) := by
    have hm : z-d = w+d := by unfold d; ring
    rw [sub_eq_add_neg,← sub_zero w] at hm
    have h' := congrArg Complex.exp hm
    rw [sub_zero,Complex.exp_add,Complex.exp_add,he] at h'
    exact (mul_left_cancel₀ (Complex.exp_ne_zero _) h').symm
  have hh := abs_lt.mp hs
  have hz : d = -d := Complex.exp_inj_of_neg_pi_lt_of_le_pi
    (by linarith) (by linarith) (by rw [Complex.neg_im]; linarith)
      (by rw [Complex.neg_im]; linarith) h
  unfold d at hz
  linear_combination hz

lemma half_parts (h : z ∈ U) :
    0 < (Complex.sinh (z/2)).re ∧
      (0 ≤ (Complex.sinh (z/2)).im ↔ 0 ≤ z.im) := by
  have he : z / 2 = z / ((2:ℝ):ℂ) := by norm_num
  have hi := abs_lt.mp h.2.1
  have hc := Real.cos_pos_of_mem_Ioo (x := z.im/2) ⟨by linarith [hi.1],by linarith [hi.2]⟩
  have hs := Real.sinh_pos_iff.mpr (half_pos h.1)
  constructor
  · rw [sinh_parts,he]
    simpa only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,Complex.div_ofReal_re,Complex.div_ofReal_im,
      mul_zero,zero_mul,sub_zero,add_zero] using mul_pos hs hc
  have hr : 0 < ratio (z/2) := by
    apply mul_pos (Real.cosh_pos _)
    rw [he,Complex.div_ofReal_im]
    apply Real.sinc_pos
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [Real.pi_pos,h.2.1]
  have hm : (Complex.sinh (z/2)).im = (z/2).im * ratio (z/2) := by
    have ha := f_im (z/2)
    rw [f,Complex.sub_im] at ha
    linarith
  rw [hm,mul_nonneg_iff_of_pos_right hr,he,Complex.div_ofReal_im]
  constructor <;> intro h' <;> linarith

lemma arg_gap (hb : 0 < b) (hv : v ∈ slit T) :
    |((T:ℂ)-v).arg - 3 * (Complex.sinh (half b T v)).arg| ≤ 3*π/2 := by
  let z := root (arg b T v)
  have hm : z ∈ U := root_mem (arg_mem hb hv)
  have he : (T:ℂ)-v = f z * b := by
    rw [show f z = _ from root_right (arg_mem hb hv),arg]
    exact (div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hb.ne')).symm
  have hiw : 0 ≤ ((T:ℂ)-v).arg ↔ 0 ≤ z.im := by
    rw [Complex.arg_nonneg_iff,he,Complex.mul_im,Complex.ofReal_im,
      Complex.ofReal_re,mul_zero,zero_add,mul_nonneg_iff_of_pos_right hb,
      f_im,mul_nonneg_iff_of_pos_right (sub_pos.mpr hm.2.2)]
  have hs := half_parts hm
  have hs' : 0 ≤ (Complex.sinh (half b T v)).arg ↔ 0 ≤ z.im :=
    Complex.arg_nonneg_iff.trans hs.2
  have ha := abs_le.mp (Complex.abs_arg_le_pi ((T:ℂ)-v))
  have ha' : |(Complex.sinh (half b T v)).arg| < π/2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs.1)
  have hh := abs_lt.mp ha'
  by_cases h : 0 ≤ z.im
  · exact abs_le.mpr ⟨by linarith [hiw.mpr h,Real.pi_pos],by linarith [hs'.mpr h,Real.pi_pos]⟩
  · have h₁ := lt_of_not_ge (mt hiw.mp h)
    have h₂ := lt_of_not_ge (mt hs'.mp h)
    exact abs_le.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

lemma phase_control (hb : 0 < b) (hv : v ∈ slit T) (i : Side)
    (hz : ‖root (arg b T v)‖ < π/4)
    {y : ℂ} (hy : ‖y‖ < π/4) :
    |(logarithm b T i v - Slit.ell 6 T v).im - y.im| < 2 * π := by
  have hg := abs_le.mp (arg_gap hb hv)
  have hm : |(dir i * half b T v).im| < π/4 := by
    apply lt_of_le_of_lt (Complex.abs_im_le_norm _)
    have he : ‖dir i‖ = 1 := by cases i <;> simp [dir]
    rw [norm_mul,he,one_mul,half,norm_div]
    norm_num
    linarith [Real.pi_pos]
  have h₁ := abs_lt.mp hm
  have h₂ := abs_lt.mp ((Complex.abs_im_le_norm y).trans_lt hy)
  rw [logarithm,Slit.ell,Complex.sub_im,Complex.sub_im,Complex.sub_im,Complex.sub_im,
    Complex.neg_im,Complex.ofReal_im,Complex.ofReal_im,show ((3:ℂ) * Complex.log (Complex.sinh (half b T v))).im =
      3 * (Complex.log (Complex.sinh (half b T v))).im by norm_num [Complex.mul_im],Complex.log_im,
    Complex.log_im]
  rw [Complex.mul_im] at h₁
  norm_num
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

lemma exp_correction (hb : 0 < b) (hv : v ∈ slit T) (i : Side) :
    Complex.exp (logarithm b T i v - Slit.ell 6 T v) = ratioAt i (root (arg b T v)) := by
  let z := root (arg b T v)
  have he : (T:ℂ)-v = f z * b := by
    rw [show f z = _ from root_right (arg_mem hb hv),arg]
    exact (div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hb.ne')).symm
  have hs : Complex.sinh (z/2) ≠ 0 := Complex.slitPlane_ne_zero (sinh_mem hb hv)
  rw [sinh_eq] at hs
  have h1 := right_ne_zero_of_mul hs
  have hz : z ≠ 0 := by intro h; simp [h] at hs
  have hb' := Complex.ofReal_ne_zero.mpr hb.ne'
  rw [Complex.exp_sub,exp_logarithm hb i hv,Slit.ell_exp (by norm_num) hv,Slit.pole,
    he,f_eq,mass,half,ratioAt,sinh_eq]
  change Complex.exp (dir i * (z/2)) / (8*b*(z/2*unit1 (z/2))^3) /
    (1 / (((6:ℝ):ℂ)*(z^3 / 6 * unit3 z * b))) =
    Complex.exp (dir i * (z/2)) * unit3 z / unit1 (z/2)^3
  push_cast
  rw [one_div,div_inv_eq_mul]
  field_simp
  ring

end Hyperbolic
end DelayedHopf
