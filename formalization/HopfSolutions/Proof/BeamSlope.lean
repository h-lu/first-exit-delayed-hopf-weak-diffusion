module

public import HopfSolutions.Proof.Forced
public import HopfSolutions.Proof.Variation

/-! Quadratic frequency control of the complex correction to the carrier slope. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Initial


open Band
variable {a : Data}

lemma shift_small (ha : a.Valid) :
    ∃ K > (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ j : ℤ, |shift a ⟨η,0,j⟩| ≤ K := by
  obtain ⟨K,hK,h⟩ := slow_residual ha
  refine ⟨K,hK,?_⟩
  filter_upwards [eta_small,h] with η he hu j
  have hi : s₀ a η - a.p - a.B*η = shift a ⟨η,0,j⟩ * η^2 := by
    simp only [s₀,shift,hlog]
    ring
  rw [hi,abs_mul, abs_of_nonneg (sq_nonneg η)] at hu
  exact le_of_mul_le_mul_right hu (pow_pos he.1 _)

lemma detune_weight (ha : a.Valid) {x : Site}
    (he : 0 < x.η) (he' : x.η ≤ 1) (hk : k a x.η ≤ 1) :
    |w a x| ≤ (4*a.D + 1) * (1+m a x^2) := by
  have hd := ha.D_pos
  have hv : v a x + k a x.η = x.η^2 * y a x + 2 * k a x.η := by
    unfold v y
    linear_combination center_eq ha he
  have hy : y a x ^ 2 ≤ 2*a.D*(1 + m a x^2) := by
    have ho : |(N a x.η:ℝ) - k₀ a x.η| ≤ 1 := odd_distance _
    have h2 := sq_le_sq.mpr (ho.trans_eq (abs_one (α := ℝ)).symm)
    rw [y,mul_pow,Real.sq_sqrt hd.le,mul_assoc]
    rw [mul_left_comm 2]
    apply mul_le_mul_of_nonneg_left _ hd.le
    unfold m
    nlinarith [sq_nonneg (((x.j:ℝ) - N a x.η) - (N a x.η - k₀ a x.η))]
  rw [w,hv,abs_mul,abs_neg]
  calc
    _ ≤ (1*|y a x|+2)*|y a x| := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      refine (abs_add_le ..).trans (add_le_add ?_ ?_)
      · rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
        gcongr
        exact pow_le_one₀ he.le he'
      · rw [abs_of_nonneg (show 0 ≤ 2*k a x.η from mul_nonneg (by norm_num) (Real.sqrt_nonneg _))]
        linarith
    _ ≤ _ := by nlinarith [sq_nonneg (|y a x| - 1),sq_abs (y a x),sq_nonneg (m a x)]

lemma slope_weight (ha : a.Valid) :
    ∃ K > (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ j : ℤ,
      ‖Z a ⟨η,0,j⟩‖ ≤ K * (1 + ((j:ℝ) - N a η)^2) := by
  obtain ⟨K,hK,h⟩ := shift_small ha
  have hd := ha.D_pos
  have hp := ha.p_pos
  refine ⟨(a.p+1)*(4*a.D+1)+K,by positivity,?_⟩
  filter_upwards [eta_small,k_small ha,h] with η he hk hs j
  let x : Site := ⟨η,0,j⟩
  have hw := detune_weight ha (x := x) he.1 he.2.1 hk.2.1
  have ht : |tilt a x| ≤ a.p*|w a x|+K := by
    refine (abs_add_le ..).trans (add_le_add ?_ (hs j))
    rw [abs_mul,abs_of_pos hp]
  change ‖Z a x‖ ≤ _ * (1 + m a x^2)
  refine (norm_sub_le ..).trans ?_
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,one_mul]
  nlinarith [mul_le_mul_of_nonneg_left hw hp.le,mul_nonneg hK.le (sq_nonneg (m a x))]

end Initial
end DelayedHopf
