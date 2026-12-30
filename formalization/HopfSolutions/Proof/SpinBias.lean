module

public import HopfSolutions.Proof.SpinNorm
public import HopfSolutions.Proof.FastSymbol

/-! Difference between the exact heat symbol and the limiting diagonal coefficients. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Spin

open Tracks Spectral Passage Growth
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X : Space} {u : Trajectory} {i : Channel} {j n : ℤ} {d m : ℕ} {S : Finset ℤ}
variable {P Q J W : Jet} {U V : ℝ → Jet} {I : Set ℝ} {f g : ℕ → ℂ}

open Fast Band
variable {T₁ ε δ H L₀ A₀ B₀ K₀ : ℝ} {ζ : ℂ} {F : Fast.System}
variable {Y Z : ℝ → Jet} {q : ℝ → ℂ}
variable {α β₀ γ e d₀ d₁ v₀ : ℝ} {ξ ζ₀ z₀ z₁ c₀ c₁ : ℂ}
variable {V₀ : Variations} {I₀ : Set ℝ} {S₀ : Finset ℤ}

def detune (a : Data) (η : ℝ) (i : Channel) (n : ℤ) :=
  -Fast.symbol a η i n - i.coeff a.Λ*(1-square n)

def phaseCost (χ : ℝ) (n : ℤ) := if n = 0 then 0 else |χ|
def heatCost₀ (a : Data) (η : ℝ) := ‖a.Λ‖ * |omega a η (N a η)|

lemma heat_zero (ha : a.Valid) : Tendsto (heatCost₀ a) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  unfold heatCost₀
  simpa using (Packet.omega_zero ha).abs.const_mul ‖a.Λ‖

lemma heat_nn (a η) : 0 ≤ heatCost₀ a η := mul_nonneg (norm_nonneg _) (abs_nonneg _)

lemma heat_error (a η i n) :
    ‖detune a η i n‖ ≤ heatCost₀ a η*square n := by
  by_cases hn : |n| = 1
  · have hs : square n = 1 := by
      rw [square,← sq_abs,show |(n:ℝ)| = 1 by exact_mod_cast hn,one_pow]
    simp [detune,Fast.symbol,hn,hs,heat_nn]
  have he : detune a η i n = i.coeff a.Λ*(omega a η (N a η):ℂ)*square n := by
    simp only [detune,Fast.symbol,hn,ite_false,neg_mul,neg_neg,square,omega]
    push_cast
    ring
  rw [he,norm_mul,norm_mul,Scaled.coeff_abs,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_real,Real.norm_of_nonneg (square_nn _)]
  exact le_rfl

def mismatch (a : Data) (χ w : ℝ) (i : Channel) (n : ℤ) :=
  reaction a χ i n - i.coeff (beta χ)*w

lemma phase_nn (χ n) : 0 ≤ phaseCost χ n := by unfold phaseCost; split <;> positivity

lemma phase_error (ha : a.Valid) (χ i n) :
    ‖reaction a χ i n - i.coeff (beta χ)*a.p‖ ≤ phaseCost χ n := by
  by_cases hn : n = 0
  · simp [reaction,phaseCost,hn]
  have he : ‖1 - i.coeff (beta χ)‖ = |χ| := by
    cases i <;> simp [beta,Channel.coeff]
  rw [reaction,ite_eq_right hn,← one_sub_mul, norm_mul,he,Complex.norm_real,
    Real.norm_of_nonneg ha.p_pos.le,phaseCost,ite_eq_right hn]
  exact mul_le_of_le_one_right (abs_nonneg _) ha.p_lt_one.le

lemma mismatch_le (ha : a.Valid) (hc : |χ| ≤ 1) (w i n) :
    ‖mismatch a χ w i n‖ ≤ phaseCost χ n + 2*|a.p-w| := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (i.coeff (beta χ)*a.p) _).trans
  apply add_le_add (phase_error ha χ i n)
  rw [← mul_sub,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    Scaled.coeff_abs]
  exact mul_le_mul_of_nonneg_right (by simpa using (Field.beta_cap hc).trans (show (1:ℝ)+1 ≤ 2 by norm_num)) (abs_nonneg _)

end Spin
end DelayedHopf
