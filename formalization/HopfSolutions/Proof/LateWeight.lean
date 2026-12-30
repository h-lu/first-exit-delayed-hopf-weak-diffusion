module

public import HopfSolutions.Proof.LateRegion

/-! Size and monotonicity of the weight along the three propagation directions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Late


open Contour Initial DiskFlow
variable {a : Data} {η B e l x α : ℝ} {z t : ℂ}

def phase (a : Data) (t : ℂ) := t.re+a.p*|t.im|
def length (a : Data) (B : ℝ) := 2*(B+cutDepth a)+B

lemma length_pos (ha : a.Valid) (hB : 0 < B) : 0 < length a B := by
  have := cutDepth_pos ha
  unfold length
  positivity

lemma width_re (ha : a.Valid) (ht : t ∈ region a η B e) : t.re ≤ B := by
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ((abs_nonneg _).trans ht.2.2) (q_pos ha))

lemma width_im (ha : a.Valid) (ht : t ∈ region a η B e) : |t.im| ≤ B-t.re :=
  ht.2.2.trans (mul_le_of_le_one_left (sub_nonneg.mpr (width_re ha ht)) ha.q_lt_one.le)

lemma bounds (ha : a.Valid) (ht : t ∈ region a η B e) :
    t.re ≤ phase a t ∧ phase a t ≤ (1-a.p*a.q)*t.re+a.p*a.q*B ∧ phase a t ≤ B := by
  have h₁ := mul_nonneg ha.p_pos.le (abs_nonneg t.im)
  have h₂ := mul_le_mul_of_nonneg_left ht.2.2 ha.p_pos.le
  have h₃ := mul_nonneg (pq_margin ha).le (sub_nonneg.mpr (width_re ha ht))
  unfold phase
  exact ⟨by linarith,by linarith,by linarith⟩

lemma norm_le (ha : a.Valid) (hB : 0 < B) (ht : t ∈ region a η B e) :
    ‖t‖ ≤ B+2*(B-t.re) := by
  have hh := width_im ha ht
  have hi : |t.re| ≤ B+(B-t.re) := abs_le.mpr ⟨by linarith,by linarith [width_re ha ht]⟩
  linarith [Complex.norm_le_abs_re_add_abs_im t]

lemma norm_length (ha : a.Valid) (hB : 0 < B) (he : 1 ≤ L η) (ht : t ∈ region a η B e) :
    ‖t‖ ≤ length a B * L η := by
  apply (norm_le ha hB ht).trans
  have h := ht.1
  unfold cut at h
  unfold length
  linarith [le_mul_of_one_le_right hB.le he]

lemma late_size (ha : a.Valid) (hB : 0 < B) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ e t, t ∈ region a η B e → η*‖t‖ ≤ 1 := by
  have hh : Tendsto (fun η => length a B*(η*L η)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using tendsto_eta_L.const_mul (length a B)
  filter_upwards [eta_small,hh.eventually (ge_mem_nhds (zero_lt_one' ℝ))] with η he hg e t ht
  exact (mul_le_mul_of_nonneg_left (norm_length ha hB he.2.2.1 ht) he.1.le).trans
    (by linarith only [hg])

lemma W_back (ha : a.Valid) (t : ℂ) (hα : |α| ≤ a.q) (hl : 0 ≤ l) :
    W a (back t α l) ≤ W a t := by
  rw [W,W,Real.exp_le_exp,back_re,back_im]
  apply mul_le_mul_of_nonneg_left _ ha.M_pos.le
  have hi := abs_add_le t.im (l*α)
  rw [abs_mul,abs_of_nonneg hl] at hi
  linarith only [mul_le_mul_of_nonneg_left hi ha.p_pos.le,
    mul_le_mul_of_nonneg_left hα (mul_nonneg ha.p_pos.le hl),mul_nonneg (pq_margin ha).le hl]

lemma W_horizontal (a : Data) (t : ℂ) (l : ℝ) :
    Real.exp (a.M*l)*W a (back t 0 l) = W a t := by
  rw [W,W,back_re,back_im,mul_zero,add_zero,← Real.exp_add]
  congr 1
  ring

lemma W_max (ha : a.Valid) (ht : t ∈ region a η B e) : W a t ≤ Real.exp (a.M*B) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (bounds ha ht).2.2 ha.M_pos.le)

lemma first_size (ha : a.Valid) (he : 0 < η) (he' : η ≤ 1) (ht : t.re ≤ cut a η) :
    Real.exp (a.M*t.re) ≤ η^4 := by
  have hc : ramp a ≤ a.M := by
    have hm := mul_pos ha.M_pos (mul_pos ha.p_pos (q_pos ha))
    rw [ramp,Data.B,div_le_iff₀ (by have := ha.c_pos; positivity)]
    linarith only [mul_pos ha.c_pos hm,mul_pos ha.c_pos ha.M_pos]
  have ht' : 0 ≤ L η → a.M * t.re ≤ -4*L η := by
    intro hl
    apply (mul_le_mul_of_nonneg_left ht ha.M_pos.le).trans
    rw [cut,cutDepth,mul_neg,← mul_assoc,neg_mul,neg_le_neg_iff]
    apply mul_le_mul_of_nonneg_right _ hl
    rw [← mul_div_assoc,le_div_iff₀ (ramp_pos ha)]
    linarith
  have hL : 0 ≤ L η := by
    rw [L_eq,neg_nonneg]
    exact Real.log_nonpos he.le he'
  apply (Real.exp_le_exp.mpr (ht' hL)).trans_eq
  rw [L_eq,neg_mul_neg,show (4:ℝ) = (4:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log he]

end Late
end DelayedHopf
