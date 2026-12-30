module

public import HopfSolutions.Proof.PeakReplace

/-! The bounded residual of the exact logarithm at fixed interior and endpoint levels. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Peak

open Tracks Spectral Passage Growth
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X : Space} {u : Trajectory} {i : Channel} {j n : ℤ} {d m : ℕ} {S : Finset ℤ}
variable {P Q J W : Jet} {U V : ℝ → Jet} {I : Set ℝ} {f g : ℕ → ℂ}

open Fast Band
variable {T₁ ε δ H L₀ A₀ B₀ K₀ : ℝ} {ζ : ℂ} {F : Fast.System}
variable {Y Z : ℝ → Jet} {q : ℝ → ℂ}
variable {α β₀ γ e d₀ d₁ v₀ : ℝ} {ξ ζ₀ z₀ z₁ c₀ c₁ : ℂ}
variable {V₀ : Variations} {I₀ : Set ℝ} {S₀ : Finset ℤ}

open Amplify
variable {Z h h₀ g₀ C C₀ C₁ C₅ B₁ K₁ M₁ D₀ ρ₀ ι : ℝ}
variable {C₆ : Covers}

open Saturate
variable {H₀ L₁ Δ t₀ h₁ κ : ℝ}
variable {A₀' : Waves} {j₁ j₂ : ℕ}
lemma interior_offset (ha : a.Valid) (hz : z ∈ Ioo 0 a.p) :
    ∃ C > (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), |shift a η z-0| ≤ C := by
  have hp := ha.p_pos
  have hi : 0 < z⁻¹-a.p⁻¹ := by
    simpa only [one_div] using sub_pos.mpr (one_div_lt_one_div_of_lt hz.1 hz.2)
  have htt : Tendsto (fun η => argument a η z) (𝓝[>] (0:ℝ)) (𝓝 (z⁻¹-a.p⁻¹)) :=
    tendsto_const_nhds.sub ((Logistic.plateau_tendsto a).inv₀ hp.ne')
  have hh := ((((htt.log hi.ne').neg).div_const (2*a.p)).sub_const 0).abs
  exact ⟨_,by exact add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one,
    hh.eventually_le_const (lt_add_one _)⟩

lemma endpoint_offset (ha : a.Valid) :
    ∃ C > (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), |shift a η a.p-L η/(2*a.p)| ≤ C := by
  have hp := ha.p_pos
  have hb := ha.B_pos
  have htt : Tendsto (fun η => a.B/(a.p*plateau a η)) (𝓝[>] (0:ℝ)) (𝓝 (a.B/(a.p*a.p))) :=
    tendsto_const_nhds.div ((Logistic.plateau_tendsto a).const_mul a.p) (by positivity)
  have hh := (((htt.log (by positivity)).neg).div_const (2*a.p)).abs
  refine ⟨abs (-Real.log (a.B/(a.p*a.p))/(2*a.p)) + 1,by positivity,?_⟩
  filter_upwards [eta_small,hh.eventually_le_const (lt_add_one _)] with η he ht
  have h₀ := he.1
  have h₁ := ha.plateau_pos h₀
  have h₂ : argument a η a.p = η*(a.B/(a.p*plateau a η)) := by
    rw [argument]
    field_simp
    rw [plateau]
    ring
  rw [shift,h₂,L_eq,Real.log_mul h₀.ne' (by positivity),← sub_div,
    show -(Real.log η+Real.log (a.B/(a.p*plateau a η))) - -Real.log η =
      -Real.log (a.B/(a.p*plateau a η)) by ring]
  exact ht

end Peak
end DelayedHopf
