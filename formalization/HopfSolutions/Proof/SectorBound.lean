module

public import HopfSolutions.Proof.PolarFactors

/-! Exponential error and the uniform incident bounds on the specified sublevel. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Sector

open Carrier Slit Hyperbolic

variable {a : Data} {χ₀ g c B : ℝ}

lemma norm_beta {χ : ℝ} (h : |χ| ≤ χ₀) (i : Channel) :
    ‖beta (signed i χ)/2‖ ≤ 1+χ₀ := by
  have he : |signed i χ| = |χ| := by cases i <;> simp [signed]
  have hu := norm_add_le (1:ℂ) (Complex.I * (signed i χ:ℂ))
  rw [norm_one,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,he] at hu
  rw [norm_div,beta]
  norm_num
  linarith [abs_nonneg χ]

lemma norm_lam (a : Data) (i : Channel) : ‖lam a (signed i a.p)‖ = ‖a.lam‖ := by
  cases i
  · rfl
  have he : lam a (signed .reflected a.p) = conj a.lam := by
    simp [lam,Data.lam,signed]
  rw [he,Complex.norm_conj]

lemma exp_bound (a : Data) (hχ : 0 < χ₀) {K : ℝ} (hK : 0 < K) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ d in 𝓝 (0:ℂ), 0 < ‖d‖ → ∀ χ : ℝ, |χ| ≤ χ₀ →
      ∀ x : ℝ, ∀ y : ℂ, ‖error a x d y‖ ≤ K * cube ‖d‖ → ∀ i : Channel,
      ‖Complex.exp (defect a x (signed i a.p) (signed i χ) d y) - 1‖ ≤ L * cube ‖d‖ := by
  let C := (1+χ₀)*K + ‖a.lam‖
  have hC : 0 < C := by unfold C; positivity
  have ht := cube_zero.const_mul C
  rw [mul_zero] at ht
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one),
    Metric.closedBall_mem_nhds (0:ℂ) zero_lt_one] with d h1 hr hd χ h x y hy i
  rw [Metric.mem_closedBall,dist_zero_right] at hr
  have hb : ‖defect a x (signed i a.p) (signed i χ) d y‖ ≤ C * cube ‖d‖ := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_mul,norm_lam]
    unfold C
    rw [add_mul,mul_assoc]
    exact add_le_add (mul_le_mul (norm_beta h i) hy (norm_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left (le_cube hd hr) (norm_nonneg _))
  rw [mul_assoc]
  exact (Complex.norm_exp_sub_one_le (hb.trans h1)).trans
    (mul_le_mul_of_nonneg_left hb zero_le_two)

lemma on_level (ha : a.Valid) (hl : Lattice a g) :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ᶠ η in 𝓝[>] (0:ℝ),
      ∀ X ∈ sublevel a η (3*g), ∀ i, c ≤ ‖Cwave a η i X‖^2 ∧ ‖Cwave a η i X‖^2 ≤ B := by
  obtain ⟨_,_,_,u,_,_,_,hu,_,_,h⟩ := hl
  obtain ⟨U,hU,hh⟩ := Band.B_upper ha 1
  refine ⟨u^2,U^2,by positivity,by positivity,?_⟩
  filter_upwards [h,hh,slow_interval ha 1] with η he hB h0 X hX i
  have hl : u ≤ ‖Cwave a η i X‖ := by
    obtain ⟨x,rfl⟩ := Quotient.exists_rep X
    exact (he.1 x hX).1 i
  have ht := hB .peak 0 h0
  rw [Band.B_zero] at ht
  obtain ⟨_,_,hh'⟩ := Band.peak_attained (Clock.C_cont a η)
  have hd := (hh' X).trans ht
  refine ⟨pow_le_pow_left₀ hu.le hl 2,pow_le_pow_left₀ (norm_nonneg _) ?_ 2⟩
  cases i
  · exact (le_add_of_nonneg_right (norm_nonneg _)).trans hd
  · exact (le_add_of_nonneg_left (norm_nonneg _)).trans hd

end Sector
end DelayedHopf
