module

public import HopfSolutions.Proof.InvertCore

/-! A common lower comparison of the sensitivity at heights at most one η apart. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Invert

open Peak Spatial
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X Y : Space} {u : Trajectory} {i : Side} {d : ℕ} {e : Extraction}
variable {P h ε δ C H h₀ h₁ g₀ C₀ C₁ C₅ K₀ K₁ M₀ M₁ D₀ ρ₀ : ℝ}
variable {V : Variations} {J : Covers} {F G : Waves}
variable {f g : ℝ → ℝ} {S : Set ℝ}

def factor (a : Data) := Real.exp a.p

lemma factor_one (ha : a.Valid) : 1 ≤ factor a := Real.one_le_exp_iff.mpr ha.p_pos.le

lemma raw_change (ha : a.Valid) (he : 0 < η) (hd : y-x ≤ η) (b χ u X) :
    (Logistic.raw a b η χ u Extraction.mixed) y X ≤ factor a*(Logistic.raw a b η χ u Extraction.mixed) x X := by
  have h₀ : Logistic.slope a η y X ≤ factor a*Logistic.slope a η x X := by
    rw [Logistic.slope,Logistic.slope,factor,← Real.exp_add,Real.exp_le_exp]
    rw [← sub_le_iff_le_add,← mul_sub,← sub_div]
    have hm : (y-(gap a η) X-(x-(gap a η) X))/η ≤ 1 := (div_le_one he).mpr (by linarith)
    exact mul_le_of_le_one_right ha.p_pos.le hm
  rw [Logistic.raw,Logistic.raw,mul_left_comm (factor a)]
  exact mul_le_mul_of_nonneg_left h₀ (Logistic.amplitude_nn ..)

lemma weight_change (hp : 0 < P) (hr : 1 ≤ R)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h₀ : x ≤ R*y) (h₂ : y ≤ R*x) :
    Logistic.weight P (Logistic.curve P x) ≤ R^6*Logistic.weight P (Logistic.curve P y) := by
  have hu := pow_le_pow_left₀ hx h₀ 2
  rw [mul_pow] at hu
  have hv := pow_le_pow_left₀ hy h₂ 2
  rw [mul_pow] at hv
  have hw : P+y^2 ≤ R^2*(P+x^2) := by
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left hp.le (one_le_pow₀ hr)) hv
  have hh := pow_le_pow_left₀ (by positivity) hw 2
  rw [mul_pow] at hh
  rw [Logistic.weight_curve hp,Logistic.weight_curve hp,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hu (sq_nonneg P)) hh
    (by positivity) (by positivity)).trans_eq (by ring)

lemma avg_change (ha : a.Valid) (he : 0 < η) (hd : |x-y| ≤ η)
    (hx : Integrable ((sensitivity a b η χ u) x) dx) (hy : Integrable ((sensitivity a b η χ u) y) dx) :
    (average a b η χ u) x ≤ (factor a)^6*(average a b η χ u) y := by
  have hp := ha.plateau_pos he
  unfold average
  rw [← integral_const_mul]
  apply integral_mono hx (hy.const_mul _)
  intro X
  dsimp only
  rw [Logistic.sensitivity_eq,Logistic.sensitivity_eq]
  by_cases hX : X ∈ (sublevel a η b.g₀)
  · rw [Logistic.profile_eq hp hX,Logistic.profile_eq hp hX]
    exact weight_change hp (factor_one ha) (Logistic.raw_nn ..) (Logistic.raw_nn ..)
      (raw_change ha he (abs_le.mp hd).2 ..)
      (raw_change ha he (by linarith only [(abs_le.mp hd).1]) ..)
  simp only [Logistic.outside hX,Logistic.weight,zero_mul,mul_zero,le_refl]

end Invert
end DelayedHopf
