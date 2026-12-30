module

public import HopfSolutions.Proof.ModalRate

/-! Radial speed and its monotonicity on a straight segment of any inclination. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Radial

open Passage Tracks Scaled Modal
open DelayedHopf.Growth hiding amp

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ R₀ x y w s u L M D : ℝ}
variable {t z c : ℂ} {Z : ℝ → ℂ} {f g h : ℝ → ℝ} {F : Frame} {I : Set ℝ}

def speed (c z : ℂ) := (c*conj z).re/‖z‖

def bend (c z : ℂ) := ‖c‖^2 - speed c z ^ 2

lemma speed_le (c z : ℂ) : |speed c z| ≤ ‖c‖ := by
  by_cases h : z = 0
  · simp [speed,h]
  rw [speed,abs_div,abs_norm,div_le_iff₀ (norm_pos_iff.mpr h)]
  exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul,Complex.norm_conj])

lemma bend_nn (c z : ℂ) : 0 ≤ bend c z := by
  unfold bend
  nlinarith only [sq_abs (speed c z),sq_le_sq₀ (abs_nonneg _) (norm_nonneg _) |>.mpr (speed_le c z)]

lemma speed_div (c z : ℂ) : (c/z).re = speed c z / ‖z‖ := by
  rw [speed,div_div,← pow_two,Complex.sq_norm,Complex.div_re,Complex.mul_re,
    Complex.conj_re,Complex.conj_im,← add_div]
  ring

lemma sq_D (hd : HasDerivAt Z (-c) s) :
    HasDerivAt (fun y => ‖Z y‖ ^ 2) (-(2*(c*conj (Z s)).re)) s := by
  have hr : HasDerivAt (fun y => (Z y).re) (-c).re s :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hd
  have hi : HasDerivAt (fun y => (Z y).im) (-c).im s :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hd
  have hh := (hr.mul hr).add (hi.mul hi)
  simp only [Complex.sq_norm,Complex.normSq_apply]
  convert hh using 1
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.neg_re,Complex.neg_im]
  ring

lemma norm_D (hd : HasDerivAt Z (-c) s) (hz : 0 < ‖Z s‖) :
    HasDerivAt (fun y => ‖Z y‖) (-speed c (Z s)) s := by
  have hh := (sq_D hd).sqrt (sq_pos_of_pos hz).ne'
  simp only [Real.sqrt_sq (norm_nonneg _)] at hh
  convert hh using 1
  unfold speed
  field_simp

lemma speed_D (hd : HasDerivAt Z (-c) s) (hz : 0 < ‖Z s‖) :
    HasDerivAt (fun y => speed c (Z y)) (-(bend c (Z s)/‖Z s‖)) s := by
  have ht : HasDerivAt (fun y => (c*conj (Z y)).re) (-(‖c‖^2)) s := by
    have hc : HasDerivAt (fun y => conj (Z y)) (conj (-c)) s :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt s hd
    have he : HasDerivAt (fun y => (c*conj (Z y)).re) (c*conj (-c)).re s :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hc.const_mul c)
    simpa [Complex.sq_norm,Complex.mul_conj] using he
  convert ht.fun_div (norm_D hd hz) hz.ne' using 1
  · rfl
  unfold bend speed
  field_simp
  ring

end Radial
end DelayedHopf
