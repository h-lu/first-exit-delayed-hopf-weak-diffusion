module

public import HopfSolutions.Proof.PeakPredict

/-! Location of the two comparison times inside the physical observation interval. -/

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
lemma side_small (a : Data) (hh : 0 < b.h₀) (K z δ : ℝ) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), -b.h₀/2 ≤ η*(-K+lower a z-δ) := by
  have ht : Tendsto (fun η : ℝ => η*(-K+lower a z-δ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using eta_tendsto.mul_const (-K+lower a z-δ)
  exact ht.eventually_const_le (by linarith)

lemma lower_side (hw : Placement a b η χ) (he : 0 < η)
    (hh : -b.h₀/2 ≤ η*(-K+lower a z-δ)) (hm : -K ≤ y)
    (hz : lower a z ≤ shift a η z) :
    0 < stamp a η χ (levelTime a η y z (-δ)) := by
  apply hw.pos.trans_le
  apply hw.start.trans
  apply (stamp_order he a χ).monotone
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith) he.le)

lemma levelTime_mono (he : 0 < η) (a y z) : StrictMono (levelTime a η y z) :=
  fun _ _ h => mul_lt_mul_of_pos_left (add_lt_add_right h _) he

lemma upper_side (he : 0 < η) (hz : shift a η z ≤ upper a z+L η/(2*a.p)) (b χ u δ) :
    stamp a η χ (levelTime a η (mEta a b η χ u .mixed) z δ) ≤
      last a b η χ u (upper a z+δ) := by
  rw [edge_eq]
  apply (stamp_order he a χ).monotone
  exact mul_le_mul_of_nonneg_left (by linarith) he.le

lemma target_eq (ha : a.Valid) (he : 0 < η) (hz : z ∈ Ioc 0 a.p) (b χ u e s) :
    Logistic.top a b η χ u e (levelTime a η (mEta a b η χ u e) z s) =
      target (plateau a η) z (Real.exp (-2*a.p*s)) := by
  have hp := ha.p_pos
  rw [Logistic.top,levelTime,mul_div_cancel_left₀ _ he.ne',shift,
    show -2*a.p*(mEta a b η χ u e + -Real.log (argument a η z)/(2*a.p)+s -
      mEta a b η χ u e) = Real.log (argument a η z) + -2*a.p*s by field_simp; ring,
    Real.exp_add,Real.exp_log (argument_pos ha he hz)]
  rfl

end Peak
end DelayedHopf
