module

public import HopfSolutions.Proof.Opening

/-! A bounded detuning penalty in the common exponent. The penalty is exact wherever the gain is positive. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Contour


variable {a : Data} {b e η A α γ l ω : ℝ} {z w : ℂ}

def deltaNu (a : Data) (η b : ℝ) (z : ℂ) :=
  min |nu a z-nu a b| (span a*η)

def exponent (a : Data) (η b A : ℝ) (z : ℂ) :=
  (φ a z-φ a b)/eps η + A*deltaNu a η b z/η^2

def scale (a : Data) (η b A : ℝ) (z : ℂ) :=
  Real.sqrt η * Real.exp (exponent a η b A z)

lemma scale_pos (he : 0 < η) (a : Data) (b A : ℝ) (z : ℂ) :
    0 < scale a η b A z := mul_pos (Real.sqrt_pos.mpr he) (Real.exp_pos _)

lemma delta_nonneg (ha : a.Valid) (he : 0 < η) (b : ℝ) (z : ℂ) :
    0 ≤ deltaNu a η b z := le_min (abs_nonneg _) (mul_pos (span_pos ha) he).le

lemma delta_lip (a : Data) (η b : ℝ) (w z : ℂ) :
    deltaNu a η b w - deltaNu a η b z ≤ |nu a w-nu a z| := by
  have ht := abs_sub_le (nu a w) (nu a z) (nu a b)
  unfold deltaNu
  rcases le_total |nu a z-nu a b| (span a*η) with h|h
  · rw [min_eq_left h]
    linarith only [ht,min_le_left |nu a w-nu a b| (span a*η)]
  · rw [min_eq_right h]
    linarith only [abs_nonneg (nu a w-nu a z), min_le_right |nu a w-nu a b| (span a*η)]

lemma scale_shift (a : Data) (η b A : ℝ) (w z : ℂ) :
    scale a η b A w = scale a η b A z *
      Real.exp (exponent a η b A w - exponent a η b A z) := by
  rw [scale,scale,mul_assoc,← Real.exp_add,add_sub_cancel]

lemma exp_step (ha : a.Valid) (hA : 0 ≤ A) (hα : |α| ≤ a.q) (hl : 0 ≤ l)
    (z : ℂ) (η b : ℝ) :
    exponent a η b A (back z α l) - exponent a η b A z ≤ 2*A*l/η^2 := by
  have hi := (delta_lip a η b (back z α l) z).trans (nu_step ha hα hl z)
  have hp : (φ a (back z α l) - φ a b)/eps η ≤ (φ a z - φ a b)/eps η :=
    div_le_div_of_nonneg_right (sub_le_sub_right (phi_mono ha hα hl z) _)
      (by unfold eps; positivity)
  unfold exponent
  rw [add_sub_add_comm]
  apply (add_le_of_nonpos_left (sub_nonpos.mpr hp)).trans
  rw [← sub_div,← mul_sub]
  exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hi hA).trans_eq
    (by ring)) (sq_nonneg _)

def dropRate (a : Data) := cost a/(4*a.c)
lemma dropRate_pos (ha : a.Valid) : 0 < dropRate a :=
  div_pos (cost_pos ha) (by have := ha.c_pos; positivity)

lemma linear_cost {K x : ℝ} (hK : 0 < K) (A : ℝ) : A*x ≤ K*x^2 + A^2/(4*K) := by
  have hd : 4*K*(A^2/(4*K)) = A^2 := mul_div_cancel₀ _ (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < 4*K by positivity)
  linarith only [sq_nonneg (2*K*x-A),hd]

lemma cost_scaled {K x : ℝ} (hK : 0 < K) (_he : 0 < η) (A : ℝ) :
    A*|x| /η^2 ≤ K*x^2/eps η + A^2/(4*K) := by
  have h := linear_cost (x := |x| / η^2) hK A
  rw [div_pow,sq_abs,← mul_div_assoc,← mul_div_assoc,← pow_mul] at h
  exact h

lemma weighted_gain (ha : a.Valid) (he : 0 < η) (hA : 0 ≤ A)
    (h : Tilt a α γ) (hv : V ω z = α*U a ω z + γ)
    (hl : 0 ≤ l) (b : ℝ) :
    (G a ω z-G a ω (back z α l))/eps η +
      (exponent a η b A (back z α l) - exponent a η b A z) ≤ A^2/(4*dropRate a) := by
  let w := back z α l
  have hδ : deltaNu a η b w-deltaNu a η b z ≤ |nu a z-nu a w| := by
    rw [abs_sub_comm]
    exact delta_lip ..
  have h₀ := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hδ hA)
    (sq_nonneg η)).trans (cost_scaled (dropRate_pos ha) he A)
  have h₁ := (div_le_div_of_nonneg_right (drop ha h hv hl) (eps_pos he).le)
  unfold exponent
  unfold dropRate at *
  simp only [div_eq_mul_inv,w] at *
  linarith only [h₀,h₁]

end Contour
end DelayedHopf
