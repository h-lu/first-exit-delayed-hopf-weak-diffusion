module

public import HopfSolutions.Proof.NearSection

/-! Exponential suppression of the initial trace uniformly in every signed Fourier index. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Initial


variable {a : Data} {η : ℝ} {s : ℂ} {j : ℤ}

lemma detune (ha : a.Valid) (η : ℝ) (j : ℤ) :
    a.R * eps η * (j:ℝ)^2 = a.p * (1 - omega a η j) := by
  rw [← zeta_re, zeta_re' ha]

lemma past_exp (ha : a.Valid) (he : 0 < η) (hs : near a η s) (j : ℤ) :
    (quad a η j s - quad a η j (-a.T)).re ≤ -(a.T^2-1)/(4*eps η) := by
  have hp := ha.p_pos
  have ht := ha.T_pos
  have he' := eps_pos he
  rw [Complex.sub_re,quad_re ha,quad_re ha,Complex.neg_im,Complex.neg_re,
    Complex.ofReal_im,Complex.ofReal_re,← sub_div,detune ha]
  have hs' := hs.1
  have h0 : 0 ≤ 1-omega a η j := by
    rw [omega,sub_sub_cancel]
    have := ha.D_pos
    positivity
  have h1 := mul_nonneg (show 0 ≤ a.p*(s.re+a.T)+s.im by
    nlinarith [hs'.1, ha.one_lt_T,(abs_le.mp hs.2.2.2.2).1]) h0
  have h2 : s.re^2 ≤ 1 := by nlinarith [hs'.1,hs'.2]
  field_simp
  linarith [sq_nonneg s.im, (abs_le.mp hs.2.2.2.1).2]

lemma past_bound (ha : a.Valid) (he : 0 < η) (hs : near a η s) (j : ℤ) :
    ‖past a η j s‖ ≤ normal/2 * (4/(a.T^2-1)) * η^4 := by
  have hT : 0 < a.T^2-1 := by nlinarith [ha.one_lt_T]
  have hh : 0 ≤ (-start a η j).re := by
    rw [start,Complex.neg_re,arg_re ha,Complex.neg_re,Complex.ofReal_re,neg_nonneg]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
      ((neg_nonpos.mpr ha.T_pos.le).trans
        (mul_nonneg (mul_nonneg ha.R_pos.le (eps_pos he).le) (sq_nonneg _)))) (sq_nonneg _)
  have hp := eps_pos he
  rw [past,norm_mul,Complex.norm_exp,mul_comm _ ‖half _‖,mul_assoc (normal/2)]
  refine mul_le_mul (half_bound hh) ?_ (Real.exp_pos _).le (half_pos normal_pos).le
  refine (Real.exp_le_exp.mpr (past_exp ha he hs j)).trans ?_
  rw [neg_div,Real.exp_neg,show 4/(a.T^2-1)*η^4 = ((a.T^2-1)/(4*eps η))⁻¹ by
    unfold eps; field_simp]
  rw [← one_div,← one_div ((a.T^2-1)/(4*eps η))]
  exact one_div_le_one_div_of_le (by positivity)
    (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))

lemma half_all (ha : a.Valid) (he : 0 < η) (hs : near a η s) (j : ℤ) :
    ‖half (arg a η j s)‖ ≤ normal/2 + normal := by
  rcases le_or_gt 0 (arg a η j s).re with h|h
  · exact (half_bound h).trans (le_add_of_nonneg_right normal_pos.le)
  refine (half_tail h).trans (add_le_add_right ?_ _)
  apply mul_le_of_le_one_right normal_pos.le
  rw [Real.exp_le_one_iff,Complex.div_ofNat_re,sq,Complex.mul_re]
  have ht : 0 ≤ (arg a η j s).re + a.p*(arg a η j s).im := by
    rw [arg_re ha,arg_im,detune ha]
    field_simp
    linarith [hs.2.1]
  have h1 : 0 ≤ (arg a η j s).im :=
    nonneg_of_mul_nonneg_right (by linarith : 0 ≤ a.p*(arg a η j s).im) ha.p_pos
  have h2 := mul_le_of_le_one_left h1 ha.p_lt_one.le
  have hb : 0 ≤ (arg a η j s).im + (arg a η j s).re := by linarith
  nlinarith [mul_nonneg hb (sub_nonneg.mpr (h.le.trans h1))]

end Initial
end DelayedHopf
