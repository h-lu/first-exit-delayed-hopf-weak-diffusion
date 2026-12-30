module

public import HopfSolutions.Proof.Basic

/-! The third-harmonic shift and unique mean-zero vector, including the reflected channels. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf


lemma beta_sum (χ : ℝ) : beta χ + conj (beta χ) = 2 := by
  simp [beta]
  ring

lemma third_eq (a : Data) (χ : ℝ) :
    third a χ = -beta χ * (a.p + Complex.I) / (8 * (1+(a.p:ℂ)^2)) := by
  have hu : (1:ℂ) + (a.p:ℂ)^2 ≠ 0 := by
    exact_mod_cast (by positivity : 0 < 1+a.p^2).ne'
  have hv : a.Λ ≠ 0 := Data.Valid.Λ_ne
  rw [third, div_eq_div_iff (mul_ne_zero (by norm_num) hv) (mul_ne_zero (by norm_num) hu)]
  have h : ((a.p:ℂ) + Complex.I) * a.Λ = 1 + (a.p:ℂ)^2 := by
    unfold Data.Λ
    linear_combination - Complex.I_sq
  linear_combination (8 * beta χ) * h

theorem resonant_eq (a : Data) (χ : ℝ) : 2 * (resonant a χ).re = gammaShift a χ := by
  have h : third a χ = (-beta χ * (a.p + Complex.I)) /
      ((8 * (1+a.p^2):ℝ):ℂ) := by rw [third_eq]; push_cast; rfl
  rw [resonant, h]
  rw [show (36:ℂ) = ((36:ℝ):ℂ) by norm_num,Complex.div_ofReal_re]
  simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.conj_re,Complex.conj_im,Complex.div_ofReal_re,Complex.div_ofReal_im,
    Complex.neg_re,Complex.neg_im,beta,Complex.one_re,Complex.one_im,Complex.I_re,
    Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,Complex.re_ofNat,Complex.im_ofNat,
    gammaShift]
  have hd : 0 < 1 + a.p^2 := by positivity
  field_simp
  ring

def correction (a : Data) (χ : ℝ) := resonant a χ - gammaShift a χ / 2 * beta χ

lemma correction_conj (a : Data) (χ : ℝ) : conj (correction a χ) = -correction a χ := by
  apply Complex.ext
  · rw [Complex.conj_re,Complex.neg_re]
    simp [correction,beta]
    linarith [resonant_eq a χ]
  · simp

def correctorVector (a : Data) (χ : ℝ) : Quad := fun i _ => i.coeff (correction a χ)

lemma corrector_valid (a : Data) (χ : ℝ) : Corrector a χ (correctorVector a χ) := by
  constructor
  · simp only [correctorVector,Channel.coeff,id_eq,correction_conj]
    ring
  · intro i j
    change _ = i.coeff (correction a χ)
    cases i <;> cases j <;>
      simp [relativeJ,Channel.coeff,Channel.other,correctorVector,correction_conj]

lemma row_sum {a : Data} {χ : ℝ} {v : Quad} (h : Corrector a χ v) (j : Side) :
    v .direct j + v .reflected j = 0 := by
  have hd := h.2 .direct j
  have hr := h.2 .reflected j
  change _ = correction a χ at hd
  change _ = conj (correction a χ) at hr
  simp only [relativeJ,Channel.coeff,Channel.other,id_eq,correction_conj] at hd hr
  have he : v .direct j + v .reflected j +
      (v .direct j.other + v .reflected j.other) = 0 := by
    cases j <;> simp only [Side.other] <;> linear_combination h.1
  rw [show conj (beta χ) = 2 - beta χ by linear_combination beta_sum χ] at hr
  linear_combination (3/4) * hd + (3/4) * hr + (1/2) * he

theorem corrector_unique (a : Data) (χ : ℝ) : ∃! v, Corrector a χ v := by
  refine ⟨correctorVector a χ,corrector_valid a χ,?_⟩
  intro v hv
  funext i j
  have h : relativeJ χ v i j = 0 := by
    unfold relativeJ
    have h0 (k : Side) : v i k + v i.other k = 0 := by
      cases i
      · exact row_sum hv k
      · exact (add_comm _ _).trans (row_sum hv k)
    rw [h0,h0,mul_zero,add_zero,mul_zero]
  have he := hv.2 i j
  rw [h,sub_zero] at he
  exact he

end DelayedHopf
