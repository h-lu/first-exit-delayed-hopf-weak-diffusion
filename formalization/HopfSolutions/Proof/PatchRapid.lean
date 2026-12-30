module

public import HopfSolutions.Proof.PatchCompare
public import HopfSolutions.Proof.ShiftRapid

/-! Polynomial losses on a fixed multiple of log time preserve errors smaller than every power. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Patch

open Tracks Spectral Passage Growth
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X : Space} {u : Trajectory} {i : Channel} {j n : ℤ} {d m : ℕ} {S : Finset ℤ}
variable {P Q J W : Jet} {U V : ℝ → Jet} {I : Set ℝ} {f g : ℕ → ℂ}

open Fast Band
variable {T₁ ε δ H L₀ A₀ B₀ K₀ : ℝ} {ζ : ℂ} {F : Fast.System}
variable {Y Z : ℝ → Jet} {q : ℝ → ℂ}
variable {α β₀ γ e d₀ d₁ v₀ : ℝ} {ξ ζ₀ z₀ z₁ c₀ c₁ : ℂ}
variable {V₀ : Variations} {I₀ : Set ℝ} {S₀ : Finset ℤ}

open Rebuild
variable {Z R₀ ξ₀ h h₀ g₀ C C₀ C₁ B₁ K₁ : ℝ} {N₀ : ℤ}
variable {F₁ F₂ : ℕ → ℤ → ℂ} {p₁ p₂ : ℤ → ℂ}

open Shift
variable {f₀ : ℝ → ℝ}

lemma logarithmic (hf : Rapid f₀) (B) :
    Rapid (fun η => Real.exp (B*L η)*f₀ η) := by
  obtain ⟨n,hn⟩ := exists_nat_gt B
  intro d
  filter_upwards [eta_small,hf (d+n)] with η he hf'
  have hp := he.1
  have hx : Real.exp (B*L η)*η^n ≤ 1 := by
    rw [← Real.exp_log (by positivity : 0 < η^n),← Real.exp_add,Real.log_pow,
      ← neg_neg (Real.log η),← L_eq,Real.exp_le_one_iff]
    linarith only [mul_le_mul_of_nonneg_right hn.le (zero_le_one.trans he.2.2.1)]
  apply (mul_le_mul_of_nonneg_left hf' (Real.exp_pos _).le).trans
  rw [pow_add,mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) hx

lemma edge_decay : Rapid (fun η => LocalPDE.decay (η^2) (width η/4)) := by
  apply ((Rapid.terminal zero_lt_one).mul zero_le_two).mono
  filter_upwards [eta_small,
    (Spin.log_time (by norm_num : (0:ℝ) < 3/4)).eventually_le_const
      (by norm_num : (0:ℝ) < 1/4)] with η he ht
  have hp := he.1
  have hh : η^(3/4:ℝ)*terminal η ≤ 1/4 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (Real.rpow_nonneg hp.le _)).trans ht
  apply (LocalPDE.decay_exp _ _).trans
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  rw [Real.exp_le_exp,div_le_iff₀ (by positivity)]
  have h₂ : width η*η^(3/4:ℝ) = η^2 := by
    change η^(5/4:ℝ)*η^(3/4:ℝ) = _
    rw [← Real.rpow_add hp]
    norm_num
  rw [← h₂]
  linarith only [mul_le_mul_of_nonneg_left hh (width_pos hp).le]

def limit (η : ℝ) := 1/((1/2:ℝ)^(smallDegree η))
def noise (B η : ℝ) :=
  B*(1/2:ℝ)^(smallDegree η) + Real.exp (-1/η) + LocalPDE.decay (η^2) (width η/4)

lemma rapid (hb : 0 ≤ B) : Rapid (noise B) :=
  ((Rapid.cut.mul hb).add (Rapid.exp zero_lt_one)).add edge_decay

lemma rapid_estimate (hb : 0 ≤ B) (A C H D : ℝ) (d : ℕ) :
    ∀ᶠ η in 𝓝[>] (0:ℝ),
      traceCost A H D * (Real.exp (C*L η)*noise B η)/η^2 ≤ (η^d)^2 := by
  have h := (((logarithmic (rapid hb) C).mul (abs_nonneg (traceCost A H D))).div 2) (d*2)
  filter_upwards [h,eta_small] with η hh he
  rw [← pow_mul]
  apply le_trans _ hh
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have hn : 0 ≤ noise B η :=
    add_nonneg (add_nonneg (by positivity) (Real.exp_pos _).le) (LocalPDE.decay_pos ..).le
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg (Real.exp_pos _).le hn)

end Patch
end DelayedHopf
