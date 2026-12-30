module

public import HopfSolutions.Proof.ZeroPower

/-! An explicit nonnegative allowance for integrating the weighted inverse-square source. -/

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

def allowance (δ : ℝ) (c z : ℂ) := 8*scale3 δ + speed c z*(4*scale3 δ - 3*scale3 ‖z‖)

lemma allowance_bounds (hc : ‖c‖ ≤ 2) (hd : 0 < δ) (hr : δ ≤ ‖z‖) :
    allowance δ c z ∈ Icc 0 (16*scale3 δ) := by
  have hu := scale_anti hd hr
  have hv := scale_pos (hd.trans_le hr)
  have hh := (speed_le c z).trans hc
  have he : |speed c z*(4*scale3 δ - 3*scale3 ‖z‖)| ≤ 2*(4*scale3 δ) := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ 4*scale3 δ - 3*scale3 ‖z‖ by linarith)]
    exact mul_le_mul hh (by linarith) (by linarith) (by norm_num)
  unfold allowance
  constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2]

lemma allowance_D (hd : HasDerivAt Z (-c) s) (hc : 1 ≤ ‖c‖)
    (hδ : 0 < δ) (hr : δ ≤ ‖Z s‖) :
    ∃ A, HasDerivAt (fun y => allowance δ c (Z y)) A s ∧
      A ≤ -(power ‖Z s‖/‖Z s‖^2) := by
  have hp := hδ.trans_le hr
  have ht := (speed_D hd hp).mul (((scale_D hd hp).const_mul 3).const_sub (4*scale3 δ))
  refine ⟨_,ht.const_add (8*scale3 δ),?_⟩
  have hh := mul_le_mul_of_nonneg_left
    (show scale3 ‖Z s‖ ≤ 4*scale3 δ-3*scale3 ‖Z s‖ by linarith only [scale_anti hδ hr])
    (div_nonneg (bend_nn c (Z s)) hp.le)
  have hu := le_mul_of_one_le_left (power_pos hp).le (one_le_pow₀ hc (n := 2))
  simp only [scale3,bend] at hh ⊢
  field_simp at hh ⊢
  linarith only [hh,mul_le_mul_of_nonneg_right hu hδ.le]
end Scalar

end ZeroMode
end DelayedHopf
