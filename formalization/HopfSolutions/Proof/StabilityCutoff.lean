module

public import HopfSolutions.Proof.StabilityZone

/-! Exponential spatial localization at the diffusive length over one long time interval. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Stability

open DampingEnergy LocalPDE Persist Picard
variable {a : Data} {η χ s t r R x y z v δ ε A B C D H K M P c q b m j T : ℝ}
variable {u : Trajectory} {X : Space}
variable {w w' V V' g h e k Z W ξ ζ ω β : ℂ}
variable {U U' Y Y' F F' G G' : ℝ → ℝ → ℂ} {f g₀ h₀ : ℝ → ℂ}

def span (η : ℝ) := η^(3/2:ℝ)
def ψ (η : ℝ) := cutoff (span η) (Picard.reach η)

lemma span_pos (he : 0 < η) : 0 < span η := Real.rpow_pos_of_pos he _

lemma span_eq (he : 0 < η) : span η = η*√η := by
  rw [span,Real.sqrt_eq_rpow,mul_comm,← Real.rpow_add_one he.ne']
  norm_num

lemma span_ratio (he : 0 < η) : η^2/span η = √η := by
  rw [span_eq he,div_eq_iff (by positivity),← mul_assoc, mul_comm (√η),mul_assoc,
    ← sq (√η),Real.sq_sqrt he.le,sq]

lemma edge : Shift.Rapid (fun η => decay (span η) (Picard.reach η)) := by
  apply ((Shift.Rapid.terminal zero_lt_one).mul zero_le_two).mono
  filter_upwards [eta_small,
    (Spin.log_time (by norm_num : (0:ℝ) < 3/16)).eventually_le_const
      (by norm_num : (0:ℝ) < 1/4)] with η he ht
  have hp := he.1
  have hh : η^(3/16:ℝ)*Fast.terminal η ≤ 1/4 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (Real.rpow_nonneg hp.le _)).trans ht
  apply (decay_exp _ _).trans
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  rw [Real.exp_le_exp,div_le_iff₀ (span_pos hp)]
  have h₂ : Persist.radius η*η^(3/16:ℝ) = span η := by
    rw [Persist.radius,span,← Real.rpow_add hp]
    norm_num
  rw [← h₂,Picard.reach]
  linarith only [mul_le_mul_of_nonneg_left hh (Persist.radius_pos hp).le]

lemma ψ_range (hx : z ∈ Icc (-(Picard.reach η)) (Picard.reach η)) : (ψ η z) ∈ Icc (0:ℝ) 1 :=
  ⟨(cutoff_range hx _).1,(cutoff_range hx _).2.trans (decay_le ..)⟩

end Stability
end DelayedHopf
