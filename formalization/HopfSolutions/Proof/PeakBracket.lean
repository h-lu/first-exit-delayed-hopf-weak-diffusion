module

public import HopfSolutions.Proof.PeakFull
public import HopfSolutions.Proof.First

/-! A two-sided margin proportional to the remaining distance to the plateau. -/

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
def target (w z r : ℝ) := (w⁻¹ + (z⁻¹-w⁻¹)*r)⁻¹
def slack (z r : ℝ) := z*(1-r)/2

lemma slack_pos (hz : 0 < z) (hr : r < 1) : 0 < slack z r :=
  half_pos (mul_pos hz (sub_pos.mpr hr))

lemma target_diff (hz : 0 < z) (hw : z < w) (hr : 0 < r) :
    target w z r - z = z*(1-r)*(w-z)/(z+(w-z)*r) := by
  have hw' := hz.trans hw
  have hd : z+(w-z)*r > 0 := add_pos hz (mul_pos (sub_pos.mpr hw) hr)
  have hh : w⁻¹ + (z⁻¹-w⁻¹)*r = (z+(w-z)*r)/(z*w) := by field_simp
  rw [target,hh,inv_div]
  field_simp
  ring

lemma separation (hz : 0 < z) (hw : z < w) (hu : w ≤ 2) (hr : r ∈ Ioo 0 1) :
    target w z r⁻¹ ≤ z - slack z r*(w-z) ∧ z + slack z r*(w-z) ≤ target w z r := by
  have hi := hr.1
  have hp := sub_pos.mpr hr.2
  have hd := sub_pos.mpr hw
  have h₁ : z+(w-z)*r ≤ 2 := by nlinarith only [hu,mul_nonneg hp.le hd.le]
  have h₂ : z*r+(w-z) ≤ 2 := by nlinarith only [hu,mul_nonneg hp.le hz.le]
  have hh : target w z r⁻¹ - z = -(z*(1-r)*(w-z)/(z*r+(w-z))) := by
    rw [target_diff hz hw (inv_pos.mpr hi)]
    have ht : 0 < z+(w-z)*r⁻¹ := by positivity
    field_simp
    ring
  have hm (D : ℝ) (hD : 0 < D) (h₀ : D ≤ 2) :
      slack z r*(w-z) ≤ z*(1-r)*(w-z)/D := by
    rw [slack,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) hD h₀
  exact ⟨by linarith only [hh,hm _ (by positivity) h₂],
    by linarith only [target_diff hz hw hi,hm _ (by positivity) h₁]⟩


lemma tolerance (ha : a.Valid) (hc : 0 < c) :
    ∃ ε δ : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε*(1+c+1/a.B) < c ∧
      0 < δ ∧ δ ≤ ε ∧ δ ≤ ε*(a.p/2) := by
  have hp := ha.p_pos
  have hb := ha.B_pos
  let ε := min 1 (c/(2*(1+c+1/a.B)))
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨ε,min ε (ε*(a.p/2)),hε,min_le_left ..,?_,by positivity,min_le_left ..,min_le_right ..⟩
  have h := (le_div_iff₀ (by positivity : 0 < 2*(1+c+1/a.B))).mp
    (show ε ≤ _ from min_le_right ..)
  linarith only [h,hc]

lemma threshold_test (hz : z ≤ a.p) (ha : a.Valid) (he : 0 < η)
    (hc : 0 < c) (hε : ε ∈ Ioc 0 1) (h₀ : ε*(1+c+1/a.B) < c)
    (hy : |y-w| ≤ ε*(plateau a η-w+η)) :
    (w ≤ z-c*(plateau a η-z) → y < z) ∧
    (z+c*(plateau a η-z) ≤ w → z < y) := by
  have hp := hz.trans_lt (ha.plateau_gt he)
  have hl := sub_pos.mpr hp
  have hh := mul_lt_mul_of_pos_right h₀ hl
  have h₁ : η ≤ 1/a.B*(plateau a η-z) := by
    rw [one_div,le_inv_mul_iff₀ ha.B_pos,plateau]
    linarith
  have h₂ := mul_le_mul_of_nonneg_left h₁ hε.1.le
  have hr := sub_nonneg.mpr hε.2
  constructor
  · intro hw
    linarith only [hh,h₂,(abs_le.mp hy).2,mul_le_mul_of_nonneg_left hw hr]
  intro hw
  linarith only [hh,h₂,(abs_le.mp hy).1,mul_le_mul_of_nonneg_left hw (add_nonneg zero_le_one hε.1.le),
    mul_pos (mul_pos hε.1 hc) hl]

end Peak
end DelayedHopf
