module

public import HopfSolutions.Proof.SpatialDifferentiate

/-! Relative seed errors measured against the response of the mixed profile. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Spatial

open Peak
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X Y : Space} {u : Trajectory} {i : Side} {j n : ℤ} {d m : ℕ} {e : Extraction}
variable {P h ε δ C H h₀ h₁ g₀ C₀ C₁ C₅ K₀ K₁ M₀ M₁ D₀ ρ₀ : ℝ}
variable {V : Variations} {J : Covers} {F G : Waves}
variable {f g : Space → ℝ} {S : Set Space}

lemma weight_lip (hp : 0 < P) (hx : x ∈ Ico 0 P) (hy : y ∈ Ico 0 P) :
    |Logistic.weight P x - Logistic.weight P y| ≤ |x-y| := by
  have hh : |1-(x+y)/P| ≤ 1 := by
    have h₁ : (x+y)/P ≤ 2 := (div_le_iff₀ hp).mpr (by linarith [hx.2,hy.2])
    have h₂ := div_nonneg (add_nonneg hx.1 hy.1) hp.le
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [show Logistic.weight P x-Logistic.weight P y = (x-y)*(1-(x+y)/P) by
    unfold Logistic.weight; ring,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) hh

lemma factor_bound (hp : 0 < P) (hr : |r-1| ≤ ε) (he : ε ≤ 1/2) (x : ℝ) :
    |(r^2-1)*((P+x^2)/(P+(r*x)^2))| ≤ 12*ε := by
  have h₀ := (abs_nonneg _).trans hr
  have h₁ : 1/2 ≤ r := by linarith only [(abs_le.mp hr).1,he]
  have h₂ : |r+1| ≤ 3 := abs_le.mpr ⟨by linarith,by linarith [(abs_le.mp hr).2]⟩
  have h₃ : (P+x^2)/(P+(r*x)^2) ≤ 4 := by
    rw [div_le_iff₀ (by positivity),mul_pow]
    have h₄ : 1 ≤ 4*r^2 := by nlinarith
    linarith only [hp,mul_le_mul_of_nonneg_right h₄ (sq_nonneg x)]
  rw [show r^2-1 = (r-1)*(r+1) by ring,abs_mul,abs_mul,abs_of_pos
    (by positivity : 0 < (P+x^2)/(P+(r*x)^2))]
  exact (mul_le_mul (mul_le_mul hr h₂ (abs_nonneg _) h₀) h₃ (by positivity)
    (by positivity)).trans_eq (by ring)

lemma relative (hp : 0 < P) (hr : |r-1| ≤ ε) (he : ε ≤ 1/2) (x) :
    |Logistic.curve P (r*x)-Logistic.curve P x| ≤ 12*ε*Logistic.weight P (Logistic.curve P x) := by
  have hw := Logistic.weight_nn hp (show Logistic.curve P x ∈ Icc 0 P from
    ⟨Logistic.curve_nn hp _, (Logistic.curve_upper hp _).le⟩)
  apply le_trans _ (mul_le_mul_of_nonneg_right (factor_bound hp hr he x) hw)
  rw [← abs_of_nonneg hw,← abs_mul, Logistic.curve_diff hp, Logistic.weight_curve hp]
  apply le_of_eq
  congr 1
  field_simp


lemma replace_profile (hp : 0 < (plateau a η)) (hr : Ratios a b η χ u K) (he : K*η^(1/3:ℝ) ≤ 1/2) (h X) :
    |(profile a b η χ u Extraction.forced) h X-(profile a b η χ u Extraction.mixed) h X| ≤ 12*(K*η^(1/3:ℝ))*(sensitivity a b η χ u) h X := by
  by_cases hx : X ∈ (sublevel a η b.g₀)
  · obtain ⟨h₁,h₂⟩ := hr X hx
    have hh := norm_ne_zero_iff.mpr h₁
    have hg := relative hp h₂ he (Logistic.raw a b η χ u .mixed h X)
    have hy : Logistic.raw a b η χ u .forced h X =
        ‖((signal a b η χ u) X).2‖/‖((signal a b η χ u) X).1‖*Logistic.raw a b η χ u .mixed h X := by
      simp only [Logistic.raw,amplitude]
      field_simp
    rw [Logistic.sensitivity_eq,Logistic.profile_eq hp hx,Logistic.profile_eq hp hx,hy]
    exact hg
  simp only [Logistic.sensitivity_eq,Logistic.outside hx,Logistic.weight,sub_self,abs_zero,
    zero_mul,mul_zero,le_refl]

end Spatial
end DelayedHopf
