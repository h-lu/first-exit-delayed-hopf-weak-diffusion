module

public import HopfSolutions.Proof.BranchInj

/-! Boundary exclusion and growth at infinity for the inverse branch. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Hyperbolic


lemma sinh_lt {x : ℝ} (hx : 0 < x) : Real.sinh x < x * Real.cosh x := by
  obtain ⟨c,hc,h⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh hx
    Real.continuous_sinh.continuousOn (fun t _ => Real.hasDerivAt_sinh t)
  rw [Real.sinh_zero,sub_zero,sub_zero,eq_div_iff hx.ne'] at h
  have ht := Real.cosh_strictMonoOn hc.1.le hx.le hc.2
  rw [← h,mul_comm x]
  exact mul_lt_mul_of_pos_right ht hx

lemma cos_sinc {y : ℝ} (hy : |y| < π) : Real.cos y ≤ Real.sinc y := by
  rcases lt_or_ge |y| (π/2) with h|h
  · exact Real.cos_le_sinc h
  · have hc := Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith)
    rw [Real.cos_abs] at hc
    exact hc.trans (Real.sinc_pos hy).le

variable {z : ℂ}

lemma V_im (h : z ∈ V) : |z.im| < π := by
  apply lt_of_le_of_ne h.2.1
  intro he
  have hπ := Real.pi_pos
  have hs : Real.sinc z.im = 0 := by
    rcases (abs_eq hπ.le).mp he with he|he
    · rw [he,Real.sinc_of_ne_zero hπ.ne',Real.sin_pi,zero_div]
    · rw [he,Real.sinc_neg,Real.sinc_of_ne_zero hπ.ne',Real.sin_pi,zero_div]
  have hh := h.2.2
  rw [ratio,hs,mul_zero] at hh
  exact one_pos.not_ge hh

lemma V_re (h : z ∈ V) (hz : z ≠ 0) : 0 < z.re := by
  apply h.1.lt_of_ne
  intro he
  have hy : z.im ≠ 0 := fun e => hz (Complex.ext he.symm e)
  have hh := h.2.2
  rw [ratio,← he,Real.cosh_zero,one_mul,Real.sinc_of_ne_zero hy] at hh
  have hab : 1 ≤ |Real.sin z.im| / |z.im| := by
    rw [← abs_div]
    exact hh.trans (le_abs_self _)
  rw [le_div_iff₀ (abs_pos.mpr hy),one_mul] at hab
  exact (Real.abs_sin_lt_abs hy).not_ge hab

lemma boundary (h : z ∈ V) (hz : z ≠ 0) (hu : z ∉ U) :
    (f z).im = 0 ∧ (f z).re < 0 := by
  have hx := V_re h hz
  have hy := V_im h
  have he := h.2.2.eq_or_lt.resolve_right (fun he => hu ⟨hx,hy,he⟩)
  refine ⟨by rw [f_im,← he,sub_self,mul_zero],?_⟩
  rw [f_re, sub_neg]
  have hs := Real.sinc_pos hy
  have hb := mul_lt_mul_of_pos_right (sinh_lt hx) hs
  rw [mul_assoc, show Real.cosh z.re * Real.sinc z.im = 1 from he.symm, mul_one] at hb
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (cos_sinc hy)
    (Real.sinh_pos_iff.mpr hx).le) hb

lemma member (h : z ∈ V) (hv : f z ∈ Complex.slitPlane) : z ∈ U := by
  have hz : z ≠ 0 := by
    intro he
    simp [he,f,Complex.mem_slitPlane_iff] at hv
  by_contra hu
  obtain ⟨h₁,h₂⟩ := boundary h hz hu
  exact (Complex.mem_slitPlane_iff.mp hv).elim h₂.not_gt (fun hn => hn h₁)

lemma zero_only (h : z ∈ V) (he : f z = 0) : z = 0 := by
  by_contra hz
  have hu : z ∉ U := fun hu => Complex.slitPlane_ne_zero (maps hu) he
  have hlt := (boundary h hz hu).2
  simp [he] at hlt

lemma growth_aux {x : ℝ} (hx : 0 ≤ x) : 2*x - 8 ≤ Real.sinh x := by
  have hex := Real.add_one_le_exp (x/2)
  have hp : 0 ≤ x/2+1 := by linarith
  have he := pow_le_pow_left₀ hp hex 2
  rw [sq (Real.exp _),← Real.exp_add,add_halves] at he
  have hn : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  rw [Real.sinh_eq]
  linarith [sq_nonneg (x-6)]

lemma sinh_le_norm (z : ℂ) : Real.sinh z.re ≤ ‖Complex.sinh z‖ := by
  rw [Real.sinh_eq,Complex.sinh, norm_div]
  rw [show ‖(2:ℂ)‖ = 2 by norm_num]
  have h := norm_sub_norm_le (Complex.exp z) (Complex.exp (-z))
  rw [Complex.norm_exp,Complex.norm_exp,Complex.neg_re] at h
  exact div_le_div_of_nonneg_right h zero_le_two

lemma growth (h : z ∈ V) : ‖z‖ ≤ ‖f z‖ + (8 + 2*π) := by
  have h₁ := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_nonneg h.1] at h₁
  have h₂ := norm_le_norm_sub_add (Complex.sinh z) z
  unfold f
  linarith [growth_aux h.1,sinh_le_norm z,h.2.1]

end Hyperbolic
end DelayedHopf
