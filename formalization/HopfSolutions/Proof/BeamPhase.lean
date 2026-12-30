module

public import HopfSolutions.Proof.BeamSlope

/-! Exact quadratic phase factorization on the complex entrance scale. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Initial


open Band
variable {a : Data} {η : ℝ}

def gap (a : Data) (η : ℝ) (j : ℤ) := |(j:ℝ)| - (N a η:ℝ)
def correction (a : Data) (η : ℝ) (z : ℂ) (j : ℤ) :=
  (η:ℂ)*Z a ⟨η,0,|j|⟩*z + (η:ℂ)^2*z^2/2
def carrierMode (a : Data) (η : ℝ) (z : ℂ) (j : ℤ) :=
  Complex.exp (a.lam*z) * incidentCoeff a η (s₀ a η) j

lemma phase_shift (ha : a.Valid) (he : 0 < η) (hk : k a η ^ 2 = 1 - a.p * a.M * η)
    (z : ℂ) (j : ℤ) :
    quad a η j (sectionTime a η z) =
      a.lam*z + quad a η j (s₀ a η) + correction a η z j := by
  have hz : zeta a η |j| = zeta a η j := by simp [zeta,omega]
  have hs := slope ha (x := ⟨η,0,|j|⟩) he hk
  simp only [slow,mul_zero,add_zero,hz] at hs
  unfold quad arg sectionTime correction
  rw [add_sub_right_comm,hs]
  have : (η:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he.ne'
  field_simp
  ring

lemma beam_shift (ha : a.Valid) (he : 0 < η) (hk : k a η ^ 2 = 1 - a.p * a.M * η)
    (z : ℂ) (j : ℤ) :
    beamTrace a η z j =
      (Real.sqrt η:ℂ) * carrierMode a η z j * Complex.exp (correction a η z j) := by
  have h : Real.sqrt η * Real.sqrt (2 * π / η) = normal := by
    rw [← Real.sqrt_mul he.le,mul_div_cancel₀ _ he.ne']; rfl
  unfold beamTrace gaussianMode carrierMode
  rw [phase_shift ha he hk,quad_phase,Complex.exp_add,Complex.exp_add,← h]
  unfold incidentCoeff phase
  push_cast
  ring

lemma correction_weight (ha : a.Valid) {B : ℝ} (hB : 0 < B) :
    ∃ K > (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ z : ℂ, ‖z‖ ≤ B * L η → ∀ j : ℤ,
      ‖correction a η z j‖ ≤ K * η * ‖z‖ * (1 + gap a η j ^ 2) := by
  obtain ⟨K,hK,h⟩ := slope_weight ha
  refine ⟨K+B,add_pos hK hB,?_⟩
  filter_upwards [eta_small,h] with η he hu z hz j
  have hv := hu |j|
  rw [Int.cast_abs] at hv
  have hw : η*‖z‖ ≤ B := by nlinarith [he.1,he.2.2.2]
  have hh : η*‖z‖/2 ≤ B*(1+gap a η j ^ 2) := by
    nlinarith [mul_nonneg hB.le (sq_nonneg (gap a η j))]
  unfold correction
  refine (norm_add_le ..).trans ?_
  simp only [norm_mul,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg he.1.le,
    Complex.norm_ofNat]
  calc
    _ = η*‖z‖*‖Z a ⟨η,0,|j|⟩‖ + η*‖z‖*(η*‖z‖/2) := by ring
    _ ≤ η*‖z‖*(K*(1+gap a η j ^ 2)) + η*‖z‖*(B*(1+gap a η j ^ 2)) :=
      add_le_add (mul_le_mul_of_nonneg_left hv (mul_nonneg he.1.le (norm_nonneg _)))
        (mul_le_mul_of_nonneg_left hh (mul_nonneg he.1.le (norm_nonneg _)))
    _ = _ := by ring

lemma incident_gauss (ha : a.Valid) :
    ∃ K > (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ j : ℤ,
      ‖incidentCoeff a η (s₀ a η) j‖ ≤ K * Real.exp (-(rate a/4)*gap a η j^2) := by
  obtain ⟨K,hK,h⟩ := F_upper ha 1
  refine ⟨K,hK,?_⟩
  filter_upwards [uniform.mp h,(linCenter_large ha).eventually (eventually_ge_atTop 0)]
    with η hu hc j
  have hv := hu 0 ⟨le_rfl,by linarith⟩ |j| (abs_nonneg _)
  have hh : F a η 0 |j| = F a η 0 j := by
    rcases le_total 0 j with hj | hj
    · rw [abs_of_nonneg hj]
    · rw [abs_of_nonpos hj,F_even]
  simpa only [gap,weight,m,Int.cast_abs,hh,F_zero] using hv

end Initial
end DelayedHopf
