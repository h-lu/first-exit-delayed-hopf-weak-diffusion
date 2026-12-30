module

public import HopfSolutions.Proof.ModCarry

/-! Cubic alias control in the shifted spatial coefficients. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Modulated

open Tracks Cells Wiener Spectral
variable {a : Data} {η r s b A B C D R L χ χ₀ K : ℝ} {f g u v : ℤ → ℂ} {p q : ℤ → ℝ}
variable {X : Space} {i j l n : ℤ} {m k d : ℕ} {w z t e : ℂ} {F : Trace}
variable {U V : ℂ → Jet} {i₀ : Channel} {x y : ℝ}
theorem triple_error (hf : Envelope a η (2*r) A f) (hg : Envelope a η (2*r) A g)
    (hz : ‖z‖ ≤ r) (hn : 0 < N a η) (hr : 0 < r) (X : Space) (d : ℕ) :
    Estimate ((r/8)^d) (lift a η X (twist a η z (conv (conv f g) f)) d -
      Spectral.triple (lift a η X (twist a η z f)) (lift a η X (twist a η z f)) (lift a η X (twist a η z g)) d)
      (cubicConst A r * leak a η r) := by
  let U := lift a η X (twist a η z f)
  let V := lift a η X (twist a η z g)
  let W := lift a η X (twist a η z (conv f g))
  have hu := lift_sum hn ((twist_env hf hz).summed hn hr) X
  have hv := lift_sum hn ((twist_env hg hz).summed hn hr) X
  have hp := hf.conv hg hn (by positivity)
  have hw := lift_sum hn ((twist_env hp hz).summed hn hr) X
  have hs : 0 < r/4 := by positivity
  have h₁ := Modulated.alias_error hf hp hz hn hr (s := r/8) (by constructor <;> linarith) X d
  have h₂ := Modulated.alias_error hf hg hz hn hr (s := r/4) ⟨hs.le,le_rfl⟩ X
  have h₃ := (twist_env hf hz).lift hn hr (s := r/4) ⟨hs.le,by linarith⟩ X
  have h₄ := product_est (U := U) (V := W - product U V) hs h₃ h₂ d
  have h₅ := halve (mul_nonneg (h₃ 0).nonneg (h₂ 0).nonneg) h₄
  rw [show r/4/2 = r/8 by ring,← product_diff hu hw (product_summed hu hv)] at h₅
  rw [show conv (conv f g) f = conv f (conv f g) from DiscreteConvolution.addRingConvolution_comm ..,Spectral.triple_eq hu hu hv,
    ← sub_add_sub_cancel _ (product U W d)]
  exact (h₁.add h₅ (by positivity)).le (le_of_eq (by unfold cubicConst; ring))

end Modulated
end DelayedHopf
