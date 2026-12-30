module

public import HopfSolutions.Proof.EnergyYoung

/-! Choice of a cutoff and a derivative weight independent of η, with a strict trace margin. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace DampingEnergy

open Heat


def density (γ : ℝ) (u y : ℂ) := ‖u‖^2 + γ*‖y‖^2

def ceiling (B : ℝ) := (B+2)+(B+2)^2

lemma absorb {U Y R B γ K : ℝ} (hB : 1 ≤ B)
    (hu : 0 ≤ U) (hk : 1 ≤ K) (hUK : U ≤ K) (hg : 0 ≤ γ)
    (h1 : γ*B*K^2 ≤ 1/2) (h2 : γ*(B+1) ≤ R/2) :
    B*(1+U^2) - U^4 - R/2*Y^2 + γ*(B*(1+U^2+U^6+Y^2)) ≤
      ceiling B - (U^2 + γ*Y^2) := by
  have hB' := zero_lt_one.trans_le hB
  have h3 : γ*B ≤ 1/2 := (le_mul_of_one_le_right (mul_nonneg hg hB'.le)
    (one_le_pow₀ hk (n := 2))).trans h1
  have h4 : γ*B*U^6 ≤ (1/2)*U^4 := by
    rw [show U^6=U^2*U^4 by ring,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hUK 2)
      (mul_nonneg hg hB'.le)).trans h1) (by positivity)
  unfold ceiling
  linarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg U),
    mul_le_mul_of_nonneg_right h2 (sq_nonneg Y),sq_nonneg (U^2-(B+2)),
    sq_nonneg (B+2),sq_nonneg U]

lemma sizes {B R : ℝ} (hB : 1 ≤ B) (hR : 0 < R) :
    ∃ K M γ : ℝ, 1 ≤ K ∧ 1 ≤ M ∧ 0 < γ ∧ M^2*γ=1 ∧
      γ*B*K^2 ≤ 1/2 ∧ γ*(B+1) ≤ R/2 ∧ 8*M*ceiling B < K^2 := by
  let D := max (2*B) (2*(B+1)/R)
  have hD : 2*B ≤ D := le_max_left _ _
  have hD1 : 1 ≤ D := by linarith
  have hD0 := zero_lt_one.trans_le hD1
  have hD2 := (div_le_iff₀ hR).mp (show 2*(B+1)/R ≤ D from le_max_right _ _)
  have hc : 0 < ceiling B := by unfold ceiling; nlinarith [sq_nonneg (B+2)]
  let K := 8*D*ceiling B+1
  have hk : 1 ≤ K := le_add_of_nonneg_left (by positivity)
  let M := D*K
  have hm : 1 ≤ M := one_le_mul_of_one_le_of_one_le hD1 hk
  have hm' := zero_lt_one.trans_le hm
  refine ⟨K,M,(M^2)⁻¹,hk,hm,by positivity,mul_inv_cancel₀ (by positivity),?_,?_,?_⟩
  · rw [← div_eq_inv_mul,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) zero_lt_two,one_mul]
    unfold M
    rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_right (hD.trans (le_self_pow₀ hD1 (by decide : 2 ≠ 0)))
      (sq_nonneg K)]
  · rw [← div_eq_inv_mul,div_le_div_iff₀ (by positivity) zero_lt_two]
    have ht : D ≤ M^2 := (le_mul_of_one_le_right hD0.le hk).trans
      (le_self_pow₀ hm (by decide : 2 ≠ 0))
    nlinarith [mul_le_mul_of_nonneg_right ht hR.le]
  · unfold M
    have hu : 8*D*ceiling B < K := lt_add_one _
    nlinarith [mul_lt_mul_of_pos_right hu (zero_lt_one.trans_le hk)]

variable {a : Data}

def Bound (a : Data) (χ₀ K M γ C : ℝ) : Prop :=
  1 ≤ K ∧ 1 ≤ M ∧ 0 < γ ∧ 0 < C ∧ M^2*γ=1 ∧ 8*M*C < K^2 ∧
    ∀ s ∈ a.window, ∀ χ : ℝ, |χ| ≤ χ₀ → ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ X : Space,
      ∀ u y z : ℂ, ‖u‖ ≤ K → ∀ q : ℝ, |q| ≤ 1 →
        production (diffusion a) γ q u y z (lower s χ u ((η:ℂ)^2 * forcing a X)) ≤
          C - density γ u y

theorem bound (ha : a.Valid) (χ₀ : ℝ) : ∃ K M γ C, Bound a χ₀ K M γ C := by
  obtain ⟨A,hA,h⟩ := lower_estimates ha χ₀
  have hb := (coarse_bounds ha hA).1
  obtain ⟨K,M,γ,hk,hm,hg,he,h1,h2,h3⟩ := sizes hb ha.R_pos
  have hc : 0 < ceiling (coarse a A) := by unfold ceiling; nlinarith [sq_nonneg (coarse a A+2)]
  refine ⟨K,M,γ,_,hk,hm,hg,hc,he,h3,fun s hs χ hχ η hη hη' X u y z hu q hq => ?_⟩
  obtain ⟨hp,hr⟩ := h s hs χ hχ η hη hη' X u
  exact (coarse_estimate (z := z) (y := y) ha hA hg.le hq hp hr).trans
    (absorb hb (norm_nonneg _) hk hu hg.le h1 h2)

end DampingEnergy
end DelayedHopf
