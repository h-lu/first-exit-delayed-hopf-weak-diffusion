module

public import HopfSolutions.Proof.SpinCenter

/-! Diffusion acts at order η times its square root in the central equation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Spin

open Tracks Spectral Passage Growth
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X : Space} {u : Trajectory} {i : Channel} {j n : ℤ} {d m : ℕ} {S : Finset ℤ}
variable {P Q J W : Jet} {U V : ℝ → Jet} {I : Set ℝ} {f g : ℕ → ℂ}

open Fast Band
variable {T₁ ε δ H L₀ A₀ B₀ K₀ : ℝ} {ζ : ℂ} {F : Fast.System}
variable {Y Z : ℝ → Jet} {q : ℝ → ℂ}
variable {α β₀ γ e d₀ d₁ v₀ : ℝ} {ξ ζ₀ z₀ z₁ c₀ c₁ : ℂ}
variable {V₀ : Variations} {I₀ : Set ℝ} {S₀ : Finset ℤ}

lemma heat_ratio (he : 0 < η) :
    eps η / (Fast.width η)^2 = η*√η := by
  rw [Fast.width_eq he,mul_pow,sq (η^(1/4:ℝ)),Fast.quarter_sq he,eps,
    div_eq_iff (by positivity)]
  linear_combination -η^3 * (Real.sq_sqrt he.le)

lemma heat_center_le (he : 0 < η) (hr : 0 < Fast.width η)
    (hp : Budget m (Fast.width η) A P) (a) :
    ‖heatCenter a η P‖ ≤ 2*‖(a.D:ℂ)*a.Λ‖*A*(η*√η) := by
  have he' : 0 < eps η := pow_pos he 4
  rw [heatCenter,norm_mul,norm_mul,norm_mul (2:ℂ),Complex.norm_real (eps η),Real.norm_of_nonneg he'.le,
    Complex.norm_ofNat,← heat_ratio he]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hp.point hr .direct 0 2) (by norm_num : (0:ℝ) ≤ 2)) (by positivity)).trans_eq
  ring

lemma feed_center (h : Conditions (actual a b η χ X) m r T K c M D) :
    ‖(η:ℂ)^2*sourceTaylor a X 0‖ ≤ D := by
  have hh := h.source .direct {0}
  rw [Finset.sum_singleton,one_mul] at hh
  simpa [line,actual,coefficients,source,Channel.coeff] using
    (pnorm_point h.radius.le (Nat.zero_le _) _).trans hh

lemma rest_le (he : 0 < η)
    (h : Conditions (actual a b η χ X) m (Fast.width η) T K c M D)
    (hk : Kept S m P) (hp : Budget m (Fast.width η) A P) :
    ‖rest a η χ X P‖ ≤ 2*‖(a.D:ℂ)*a.Λ‖*A*(η*√η) +
      M*(6*A*high S m (Fast.width η) P^2) + D := by
  apply (norm_add_le ..).trans
  apply add_le_add _ (feed_center h)
  apply (norm_sub_le ..).trans
  apply add_le_add (heat_center_le he h.radius hp a)
  rw [norm_mul]
  have hh : ‖beta χ‖ ≤ M := by
    simpa [actual,coefficients,Channel.coeff] using h.factor .direct
  exact mul_le_mul hh (cubic_center h.radius hk hp .direct) (norm_nonneg _) h.cubic

end Spin
end DelayedHopf
