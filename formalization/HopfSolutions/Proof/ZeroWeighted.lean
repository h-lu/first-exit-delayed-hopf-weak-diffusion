module

public import HopfSolutions.Proof.ZeroAngle

/-! The integrated quantity for the direct mode on a straight upper characteristic. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace ZeroMode

open Passage Tracks Spectral Carrier Scaled Modal Segment
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ}
variable {J : Jet} {P Q : Field.Packet} {f g : Field.Series}
variable {G : Trace} {U V : ℂ → Jet} {S : Set ℂ}

namespace Scalar
open Radial
variable {D : ℝ} {Z : ℝ → ℂ} {l : ℝ → ℝ}

structure Inequality (η χ χ₀ K M : ℝ) (c : ℂ) (Z : ℝ → ℂ) (l : ℝ → ℝ)
    (I : Set ℝ) : Prop where
  lower : 1 ≤ ‖c‖
  cap : ‖c‖ ≤ 2
  rate : 0 ≤ K
  fee : 0 ≤ M
  phase : |χ| ≤ χ₀
  deriv : ∀ s ∈ I, HasDerivAt Z (-c) s
  slit : ∀ s ∈ I, Z s ∈ Complex.slitPlane
  range : ∀ s ∈ I, Range η ‖Z s‖
  sign : ∀ s ∈ I, 0 ≤ turn c (Z s)
  nn : ∀ s ∈ I, 0 ≤ l s
  cont : ContinuousOn l I
  growth : ∀ s ∈ I, Support l I s
    ((c*principal χ (Z s)).re*l s +
      (K*(sumWeight η ‖Z s‖/‖Z s‖)*l s + M*η/‖Z s‖^2))

def weighted (η M δ : ℝ) (c : ℂ) (Z : ℝ → ℂ) (l : ℝ → ℝ) (s : ℝ) :=
  l s*power ‖Z s‖ + M*η*allowance δ c (Z s)

namespace Inequality
variable (h : Inequality η χ χ₀ K M c Z l I)
include h

lemma step (hs : s ∈ I) (hδ : 0 < δ) (hr : δ ≤ ‖Z s‖) :
    ∃ d, HasDerivWithinAt (fun y => clock K χ₀ η c (Z y)) d I s ∧
      Support (weighted η M δ c Z l) I s (d * weighted η M δ c Z l s) := by
  have hb := h.range s hs
  obtain ⟨d,hd,h₁,h₂⟩ := clock_D (h.deriv s hs) h.lower (h.slit s hs) hb h.rate
    h.phase (h.sign s hs)
  obtain ⟨u,hu,h₃⟩ := allowance_D (h.deriv s hs) h.lower hδ hr
  have ht := (h.growth s hs).mul (power_D (h.deriv s hs) hb.rp).hasDerivWithinAt
    (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) hs
  refine ⟨d,hd.hasDerivWithinAt,?_⟩
  apply (ht.add (Support.of_deriv (hu.const_mul (M*η)).hasDerivWithinAt)).le
  have hh := mul_nonneg h.fee hb.ep.le
  have hp := mul_nonneg (h.nn s hs) (power_pos hb.rp).le
  have hv := (allowance_bounds h.cap hδ hr).1
  unfold weighted
  simp only [div_eq_mul_inv] at h₂ h₃ ⊢
  linarith only [mul_le_mul_of_nonneg_right h₂ hp,mul_le_mul_of_nonneg_left h₃ hh,
    mul_nonneg h₁ (mul_nonneg hh hv)]
end Inequality
end Scalar

end ZeroMode
end DelayedHopf
