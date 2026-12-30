module

public import HopfSolutions.Proof.PeakRelative

/-! The exact logarithmic displacement, including its endpoint dependence on the plateau. -/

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
def argument (a : Data) (η z : ℝ) := z⁻¹-(plateau a η)⁻¹
def shift (a : Data) (η z : ℝ) := -Real.log (argument a η z)/(2*a.p)
def lower (a : Data) (z : ℝ) := -Real.log (z⁻¹)/(2*a.p)
def upper (a : Data) (z : ℝ) := -Real.log (a.B/(2*z))/(2*a.p)
def levelTime (a : Data) (η y z s : ℝ) := η*(y+shift a η z+s)

lemma argument_pos (ha : a.Valid) (he : 0 < η) (hz : z ∈ Ioc 0 a.p) :
    0 < argument a η z :=
  sub_pos.mpr (by
    simpa only [one_div] using one_div_lt_one_div_of_lt hz.1 (hz.2.trans_lt (ha.plateau_gt he)))

lemma shift_bounds (ha : a.Valid) (he : 0 < η) (hp : plateau a η ≤ 2)
    (hz : z ∈ Ioc 0 a.p) :
    shift a η z ∈ Icc (lower a z) (upper a z+L η/(2*a.p)) := by
  have h₁ := hz.1
  have h₂ := ha.plateau_pos he
  have h₃ := ha.p_pos
  have hb := ha.B_pos
  have hh : a.B/(2*z)*η ≤ argument a η z := by
    have hg : a.B*η ≤ plateau a η-z := by rw [plateau]; linarith [hz.2]
    have hv := div_le_div_of_nonneg_left (show 0 ≤ a.B*η by positivity)
      (mul_pos h₂ h₁) (mul_le_mul_of_nonneg_right hp h₁.le)
    rw [argument]
    apply le_trans (b := (a.B*η)/(2*z)) (by exact le_of_eq (by ring))
    apply hv.trans
    field_simp
    linarith
  have hv := argument_pos ha he hz
  have hm := Real.log_le_log (by positivity) hh
  rw [Real.log_mul (by positivity) he.ne'] at hm
  have hl := Real.log_le_log hv
    (show argument a η z ≤ z⁻¹ from sub_le_self _ (inv_nonneg.mpr h₂.le))
  unfold shift upper lower
  rw [L_eq,← add_div]
  exact ⟨div_le_div_of_nonneg_right (neg_le_neg hl) (by positivity),
    div_le_div_of_nonneg_right (by linarith) (by positivity)⟩

lemma predict (a b η χ u e ρ s) :
    stamp a η χ (levelTime a η (mEta a b η χ u e) (ρ^2) s) =
      peakPrediction a b η χ u e ρ + eps η*s := by
  rw [stamp,levelTime,peakPrediction,shift,argument,eps]
  ring

end Peak
end DelayedHopf
