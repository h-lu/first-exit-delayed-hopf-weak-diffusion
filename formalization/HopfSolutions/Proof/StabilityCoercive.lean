module

public import HopfSolutions.Proof.StabilityShear

/-! The small phase change preserves uniform ellipticity. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Stability

open DampingEnergy LocalPDE Persist Picard
variable {a : Data} {η χ s t r R x y z v δ ε A B C D H K M P c p q b m j T : ℝ}
variable {u : Trajectory} {X : Space}
variable {w w' V V' g h e k Z W ξ ζ ω β : ℂ}
variable {U U' Y Y' F F' G G' : ℝ → ℝ → ℂ} {f g₀ h₀ : ℝ → ℂ}

lemma shear_change (χ : ℝ) (z : ℂ) : ‖shear χ z-z‖ ≤ |χ| * ‖z‖ := by
  rw [shear,sub_right_comm,sub_self,zero_sub,norm_neg,norm_mul,norm_mul,Complex.norm_I,
    one_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)

lemma shear_le (hc : |χ| ≤ 1) (z : ℂ) : ‖shear χ z‖ ≤ 2*‖z‖ := by
  linarith only [norm_le_norm_sub_add (shear χ z) z,
    (shear_change χ z).trans (mul_le_of_le_one_left (norm_nonneg _) hc)]

lemma shear_lower (hc : |χ| ≤ 1) (z : ℂ) : ‖z‖ ≤ 2*‖shear χ z‖ := by
  simpa only [shear_flip] using shear_le (χ := -χ) (by rwa [abs_neg]) (shear χ z)

lemma shear_dot (hc : |χ| ≤ 1) (w z : ℂ) :
    dot w z - dot (shear χ w) (shear χ z) ≤ 3*|χ| *‖w‖*‖z‖ := by
  have h₁ := (real_inner_le_norm (w-shear χ w) z).trans
    (mul_le_mul_of_nonneg_right ((norm_sub_rev ..).le.trans (shear_change χ w)) (norm_nonneg _))
  have h₂ := (real_inner_le_norm (shear χ w) (z-shear χ z)).trans
    (mul_le_mul (shear_le hc w) ((norm_sub_rev ..).le.trans (shear_change χ z))
      (norm_nonneg _) (by positivity))
  rw [inner_sub_left] at h₁
  rw [inner_sub_right] at h₂
  unfold dot
  linarith only [h₁,h₂]


lemma phase_margin (ha : a.Valid) (hc : |χ| ≤ Spin.angle a) :
    3*|χ| * ‖(diffusion a)‖ ≤ a.R/2 := by
  have hv : ‖(diffusion a)‖ ≤ 2*a.D := by
    unfold diffusion
    apply (norm_sub_le ..).trans
    rw [norm_mul,Complex.norm_I,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg ha.R_pos.le,Real.norm_of_nonneg ha.D_pos.le]
    linarith only [ha.2.1]
  have hm := Spin.cond_pos ha
  have h := (le_div_iff₀ (by positivity : 0 < 32*Spin.cond a)).mp (hc.trans (min_le_right ..))
  have h₁ : 64*|χ| ≤ a.p := by
    linarith only [h,mul_le_mul_of_nonneg_left (Spin.two_le ha) (abs_nonneg χ)]
  have h₂ := mul_le_mul_of_nonneg_left h₁ ha.D_pos.le
  rw [ha.D_mul_p] at h₂
  linarith only [h₂,ha.R_pos,mul_le_mul_of_nonneg_left hv (abs_nonneg χ)]

lemma elliptic (ha : a.Valid) (hc : |χ| ≤ Spin.angle a) (z : ℂ) :
    a.R/2*‖z‖^2 ≤ dot (shear χ z) (shear χ ((diffusion a)*z)) := by
  have h₁ := shear_dot (Spin.angle_one hc) z ((diffusion a)*z)
  rw [dot,dot_mul,diffusion_re,norm_mul] at h₁
  linarith only [h₁,mul_le_mul_of_nonneg_right (phase_margin ha hc) (sq_nonneg ‖z‖)]

end Stability
end DelayedHopf
