module

public import HopfSolutions.Proof.SpinPowerBound
public import HopfSolutions.Proof.RebuildSplit

/-! Taylor projection of the physical cubic on an arbitrary fixed bounded set. -/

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

lemma value_cube (hl : Lines P) (hu : Budget m r A P) (hr : 0 < r)
    (hx : ∀ n d, P .reflected n d = conj (P .direct (-n) d))
    (hz : |Z| ≤ r/2) (N₀ X) :
    let U := value m N₀ X Z (line P .direct)
    ‖value m N₀ X Z (line (cubic P) .direct) - (‖U‖^2 : ℝ)*U‖ ≤ 2*A^3*(1/2)^m := by
  let F := line P .direct
  let G := line P .reflected
  let V := value m N₀ X Z
  have hf : ∀ d, Summable (F d) := hl _
  have hg : ∀ d, Summable (G d) := hl _
  have hF := hu.bound .direct
  have hG := hu.bound .reflected
  have hv : ‖V F‖ ≤ A := value_le hF hr (by linarith) N₀ X
  have he : V G = conj (V F) := conj_value (fun d => funext fun n => hx n d) ..
  have ht : ‖V (product F G) - (‖V F‖ ^ 2 : ℝ)‖ ≤ A*A*(1/2)^m := by
    have hh := value_mul hf hg hF hG hr hz N₀ X
    change ‖V (product F G)-V F*V G‖ ≤ _ at hh
    simpa only [he,Complex.mul_conj,Complex.normSq_eq_norm_sq] using hh
  have h₁ := value_mul hf (product_summed hf hg) hF
    (hF.product hG hr freq_one freq_one freq_one freq_mul) hr hz N₀ X
  have := hu.nn
  have h₂ := mul_le_mul ht hv (norm_nonneg _) (by positivity)
  rw [← norm_mul,sub_mul] at h₂
  dsimp only
  rw [Tracks.cubic_eq,line_triple hl hl hl]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (V (product F G)*V F) _).trans
  rw [mul_comm (V (product F G))]
  rw [mul_comm (V (product F G))] at h₂
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end Patch
end DelayedHopf
