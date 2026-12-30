module

public import HopfSolutions.Proof.PeakBracket

/-! A single error bound uniform in the distance from the saturation plateau. -/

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
lemma relative (ha : a.Valid) (he : 0 < η) (hε : 0 < ε)
    (h₁ : δ ≤ ε) (h₂ : δ ≤ ε*(a.p/2))
    (hw : w ∈ Icc 0 (plateau a η)) (hc : Controlled a η δ w ξ) :
    |‖ξ‖^2-w| ≤ ε*(plateau a η-w+η) := by
  obtain ⟨hl,hu⟩ := hw
  rcases le_total w (a.p/2) with h|h
  · exact hc.1.trans (h₂.trans (mul_le_mul_of_nonneg_left
      (by linarith [ha.plateau_gt he]) hε.le))
  apply (hc.2 h).trans
  have hp := ha.plateau_pos he
  have hv : Logistic.weight (plateau a η) w ≤ plateau a η-w := by
    rw [Logistic.weight,one_sub_div hp.ne',← mul_div_assoc,div_le_iff₀ hp,mul_comm]
    exact mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hu)
  exact mul_le_mul h₁ (add_le_add hv le_rfl)
    (add_nonneg (Logistic.weight_nn hp ⟨hl,hu⟩) he.le) hε.le

def Approximation (a : Data) (b : Setup) (χ₀ : ℝ) :=
  ∀ C ε : ℝ, 0 < ε → Uniform a χ₀ fun η χ u =>
    0 < last a b η χ u C ∧ last a b η χ u C ∈ a.window ∧
    ∀ h : ℝ, stamp a η χ h ∈ Icc (-a.T) (last a b η χ u C) → ∀ X,
      let W := profile a b η χ u .mixed h X
      |‖u (stamp a η χ h) X‖^2-W| ≤ ε*(plateau a η-W+η)

lemma approximation (ha : a.Valid) (hf : Full a b χ₀) : Approximation a b χ₀ := by
  intro C ε hε
  have hp := ha.p_pos
  let δ := min ε (ε*(a.p/2))
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [eta_small,hf C δ hd] with η he h χ hc u hu
  obtain ⟨hl,hw,hh⟩ := h _ hc _ hu
  refine ⟨hl,hw,fun t ht X => ?_⟩
  have hs := Logistic.mem (ha.plateau_pos he.1) b χ u .mixed t X
  exact relative ha he.1 hε (min_le_left ..) (min_le_right ..)
    ⟨hs.1,hs.2.le⟩ (hh t ht X)

end Peak
end DelayedHopf
