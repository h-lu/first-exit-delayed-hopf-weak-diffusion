module

public import HopfSolutions.Proof.PeakOffsets

/-! Ordinary peak estimates recovered from the two fixed-level offset bounds. -/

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
lemma predicted (he : 0 < η) (hm : |mEta a b η χ u .mixed| ≤ K)
    (hz : |shift a η (ρ^2)-x| ≤ C) :
    |peakPrediction a b η χ u .mixed ρ - (sc a η χ + eps η * x)| ≤ (K+C)*eps η := by
  have h : peakPrediction a b η χ u .mixed ρ - (sc a η χ + eps η * x) =
      (mEta a b η χ u .mixed + (shift a η (ρ^2)-x))*eps η := by
    rw [peakPrediction,shift,argument]
    ring
  rw [h,abs_mul,abs_of_pos (eps_pos he)]
  exact mul_le_mul_of_nonneg_right ((abs_add_le ..).trans (add_le_add hm hz)) (eps_pos he).le

lemma ordinary_at (hn : a.p ∉ exceptional) (hs : SignalBounds a b χ₀ d)
    (hf : RefinedPeak a b χ₀ .mixed) (hρ : ρ ∈ Ioc 0 (√a.p)) (f : ℝ → ℝ)
    (hg : ∃ C > (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), |shift a η (ρ^2)-f η| ≤ C) :
    ∃ K > (0:ℝ), Uniform a χ₀ fun η χ u =>
      ∃ s, First a .peak u ρ s ∧ |s-(sc a η χ+eps η*f η)| ≤ K*eps η := by
  obtain ⟨C,hC,hg⟩ := hg
  obtain ⟨_,K,_,hK,hs⟩ := hs
  refine ⟨1+(K+C),by positivity,?_⟩
  filter_upwards [eta_small,hg,hs,hf _ hρ 1 zero_lt_one] with η he ht hy hz χ hc u hu
  obtain ⟨_,_,_,_,_,_,h⟩ := hy _ hc _ hu
  obtain ⟨_,_,s,h₁,h₂⟩ := hz _ hc _ hu
  refine ⟨s,h₁,?_⟩
  rw [add_mul]
  exact (abs_sub_le ..).trans (add_le_add h₂ (predicted he.1 (h hn).1 ht))

theorem ordinary (ha : a.Valid) (hn : a.p ∉ exceptional)
    (hs : SignalBounds a b χ₀ d) (hf : RefinedPeak a b χ₀ .mixed) :
    OrdinaryPeaks a χ₀ := by
  have hp := Real.sqrt_pos.mpr ha.p_pos
  have hq := Real.sq_sqrt ha.p_pos.le
  constructor
  · intro ρ hρ
    have hz : ρ^2 ∈ Ioo 0 a.p := ⟨sq_pos_of_pos hρ.1,
      by nlinarith only [hρ.1,hρ.2,hq]⟩
    simpa only [mul_zero,add_zero] using ordinary_at hn hs hf
      (show ρ ∈ Ioc 0 (√a.p) from ⟨hρ.1,hρ.2.le⟩) (fun _ => 0) (interior_offset ha hz)
  simpa only [← mul_div_assoc] using ordinary_at hn hs hf
    (show √a.p ∈ Ioc 0 (√a.p) from ⟨hp,le_rfl⟩) (fun η => L η/(2*a.p))
    (by rw [hq]; exact endpoint_offset ha)

end Peak
end DelayedHopf
