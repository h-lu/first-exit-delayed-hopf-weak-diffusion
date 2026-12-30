module

public import HopfSolutions.Proof.FastFixed

/-! The exact diagonal multiplier with the nearly resonant pair separated. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Fast

open Tracks Passage Spectral
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ x y s t T A M D : ℝ}
variable {z c : ℂ} {I : Set ℝ} {i : Channel} {X : Space} {m d : ℕ} {n : ℤ}
variable {J P Q : Jet} {U V W : ℝ → Jet} {p q : ℤ → ℝ}
variable {F : System}

def symbol (a : Data) (η : ℝ) (i : Channel) (n : ℤ) :=
  if |n| = 1 then (0:ℂ) else -i.coeff a.Λ * omega a η (n*N a η)

def heatCost (a : Data) := 8/a.p

lemma cost_one (ha : a.Valid) : 1 ≤ heatCost a := by
  rw [heatCost,le_div_iff₀ ha.p_pos]
  linarith [ha.p_lt_one]

lemma symbol_zero (a : Data) (η : ℝ) (i) : symbol a η i 0 = -i.coeff a.Λ := by
  simp [symbol,omega]

lemma symbol_re (a : Data) (η : ℝ) (i) (hn : |n| ≠ 1) :
    (symbol a η i n).re = a.p*(a.D*eps η*(N a η:ℝ)^2*|(n:ℝ)|^2 - 1) := by
  rw [symbol,ite_eq_right hn,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re]
  cases i <;> simp [omega,Channel.coeff,Data.Λ] <;> ring

lemma gap_high (ha : a.Valid) (hh : Late.normal a η) (i : Channel) (hn : 2 ≤ |n|) :
    freq n^2 ≤ heatCost a * (symbol a η i n).re := by
  rw [symbol_re a η i (by omega),heatCost,← mul_assoc,div_mul_cancel₀ _ ha.p_pos.ne',freq]
  have ht : (2:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast hn
  have h₁ : 3/4 ≤ a.D*eps η*(N a η:ℝ)^2 := by
    have hb := hh.2
    unfold omega at hb
    linarith
  nlinarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg |(n:ℝ)|),ht,
    sq_nonneg (|(n:ℝ)|-2)]

lemma heat_symbol (ha : a.Valid) (hh : Late.normal a η) :
    Heat (symbol a η) (heatCost a) := by
  refine ⟨cost_one ha,fun i => ?_,fun i n hn => ?_,fun i n hn => ?_⟩
  · cases i <;> simp [symbol_zero,Channel.coeff,Data.Λ,ha.p_pos.le]
  · by_cases hv : |n| = 1
    · simp [symbol,hv]
    have hp := (sq_nonneg _).trans (gap_high ha hh i (show 2 ≤ |n| by have := abs_pos.mpr hn; omega))
    exact nonneg_of_mul_nonneg_right hp (zero_lt_one.trans_le (cost_one ha))
  · have hv : (1:ℝ) < |(n:ℝ)| := by unfold freq at hn; linarith
    exact gap_high ha hh i (show 2 ≤ |n| by exact_mod_cast hv)

lemma drift_shift (he : 0 < η) (hn : |n| ≠ 1) (a : Data) (z : ℂ) (i) :
    Emission.drift₀ a η z i n + symbol a η i n = (η:ℂ)*Scaled.shift a η z := by
  rw [Scaled.shift,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr he.ne')]
  cases i <;> simp [Emission.drift₀,symbol,hn,omega,Channel.coeff,Data.Λ] <;> ring


lemma drift_one (he : 0 < η) (hn : |n| = 1) (a : Data) (z : ℂ) (i : Channel) :
    Emission.drift₀ a η z i n + symbol a η i n =
      (η:ℂ)*Growth.principal a η 0 0 0 z i n := by
  have hu : n ≠ 0 := by rintro rfl; norm_num at hn
  have hv := Complex.ofReal_ne_zero.mpr he.ne'
  rw [Growth.principal,Growth.diagonal_eq he]
  simp only [params,velocity,ite_eq_right hu,Emission.drift₀,symbol,ite_eq_left hn,
    diffusion,eps,Complex.ofReal_pow]
  field_simp
  ring

lemma drift_bound (he : η ∈ Ioc 0 1) (ht : Scaled.Detuning a η D z) (i n) :
    ‖Emission.drift₀ a η z i n + symbol a η i n‖ ≤ (D+‖a.lam‖)*η := by
  have hd := (norm_nonneg _).trans ht.size
  by_cases hn : |n| = 1
  · rw [drift_one he.1 hn,norm_mul,Complex.norm_real,Real.norm_of_nonneg he.1.le,mul_comm]
    refine mul_le_mul_of_nonneg_right ((norm_le_norm_sub_add _ (i.coeff a.lam)).trans ?_) he.1.le
    rw [Scaled.coeff_abs]
    exact add_le_add ((ht.one 0 0 0 i n hn).trans (mul_le_of_le_one_right hd he.2)) le_rfl
  rw [drift_shift he.1 hn,norm_mul,Complex.norm_real,Real.norm_of_nonneg he.1.le,mul_comm]
  exact mul_le_mul_of_nonneg_right (ht.size.trans (le_add_of_nonneg_right (norm_nonneg _))) he.1.le

end Fast
end DelayedHopf
