module

public import HopfSolutions.Proof.ComplexMode
public import HopfSolutions.Proof.SlowTimes

/-! Uniform slow-time bounds on logarithmically long complex entrance sections. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Initial


variable {a : Data} {η : ℝ}

def near (a : Data) (η : ℝ) (s : ℂ) : Prop :=
  s.re ∈ Icc a.p 1 ∧ a.p ≤ s.re + a.p*s.im ∧
    ‖s-(a.p:ℂ)‖ ≤ 2*a.B*η ∧ |s.im| ≤ (a.T^2-1)/4 ∧ |s.im| ≤ a.p

lemma slow_residual (ha : a.Valid) :
    ∃ K > (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), |s₀ a η - a.p - a.B*η| ≤ K*η^2 := by
  let U := a.p*a.H^2/4
  let V := 15/(2*a.M)
  have hu : 0 < U := by have := ha.p_pos; have := ha.H_pos; unfold U; positivity
  have hv : 0 < V := by have := ha.M_pos; unfold V; positivity
  refine ⟨U+V,add_pos hu hv,?_⟩
  filter_upwards [eta_small] with η he
  rw [show s₀ a η - a.p - a.B*η = (-U+V*(η*L η))*η^2 by unfold s₀ U V; ring,
    abs_mul,abs_of_nonneg (sq_nonneg η)]
  have hl : 0 ≤ η * L η := mul_nonneg he.1.le (zero_le_one.trans he.2.2.1)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [abs_le]
  constructor <;> nlinarith [he.2.2.2]

lemma near_of_dist (ha : a.Valid) (he : 0 < η)
    (h1 : 2*a.B*η ≤ 1-a.p) (h2 : a.B*η ≤ a.T^2-1) (h3 : a.B*η ≤ a.p)
    {s : ℂ} (hs : ‖s-((a.p:ℂ)+a.B*η)‖ ≤ a.B*η/4) : near a η s := by
  have hp := ha.p_pos
  have hB := ha.B_pos
  have hr := (Complex.abs_re_le_norm _).trans hs
  have hi := (Complex.abs_im_le_norm _).trans hs
  simp only [Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_mul,sub_zero,
    add_zero] at hr hi
  rw [abs_le] at hr
  refine ⟨⟨by linarith,by linarith⟩,?_,?_,by linarith,by linarith⟩
  · have hlo := (abs_le.mp hi).1
    nlinarith [mul_le_mul_of_nonneg_left hlo hp.le,
      mul_le_mul_of_nonneg_right ha.p_lt_one.le (mul_pos hB he).le]
  have ht : s - (a.p:ℂ) = s - ((a.p:ℂ)+a.B*η) + (a.B*η:ℝ) := by push_cast; ring
  rw [ht]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real,Real.norm_of_nonneg (mul_pos hB he).le]
  linarith

lemma near_section (ha : a.Valid) (B : ℝ) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ z : ℂ, ‖z‖ ≤ B * L η → near a η (sectionTime a η z) := by
  obtain ⟨K,hK,h⟩ := slow_residual ha
  have hB := ha.B_pos
  have ht := eta_tendsto.const_mul a.B
  have hu := eta_tendsto.const_mul (2*a.B)
  have hv := eta_tendsto.const_mul (K+B)
  rw [mul_zero] at ht hu hv
  filter_upwards [h,eta_small,ht.eventually_le_const ha.p_pos,
    ht.eventually_le_const (show 0 < a.T^2-1 by nlinarith [ha.one_lt_T]),
    hu.eventually_le_const (sub_pos.mpr ha.p_lt_one),hv.eventually_le_const
      (show 0 < a.B/4 by positivity)] with η h0 he h1 h2 h3 h4 z hz
  have hp := he.1
  have hB' : 0 ≤ B := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hz)
    (zero_lt_one.trans_le he.2.2.1)
  apply near_of_dist ha hp h3 h2 h1
  rw [sectionTime,show (s₀ a η:ℂ)+(η:ℂ)^3*z-((a.p:ℂ)+a.B*η) =
      (s₀ a η-a.p-a.B*η:ℝ)+(η:ℂ)^3*z by push_cast; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_real,Real.norm_of_nonneg hp.le]
  linarith [mul_le_mul_of_nonneg_left hz (pow_pos hp 3).le,
    mul_le_mul_of_nonneg_left he.2.2.2 (show 0 ≤ B*η^2 by positivity),
    mul_le_mul_of_nonneg_right h4 hp.le]

end Initial
end DelayedHopf
