module

public import HopfSolutions.Proof.SpinRows

/-! A two-sided norm comparison uniform in the angular frequency and the Taylor degree. -/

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

def rows (a : Data) (χ : ℝ) (P : Jet) : Jet :=
  fun i n => diag χ i n • P i n + swap a χ i n • P i.other n

def cond (a : Data) := 2+(1-a.p)⁻¹

lemma two_le (ha : a.Valid) : 2 ≤ cond a :=
  le_add_of_nonneg_right (inv_pos.mpr (sub_pos.mpr ha.p_lt_one)).le

lemma cond_pos (ha : a.Valid) : 0 < cond a := zero_lt_two.trans_le (two_le ha)

lemma pair_upper (ha : a.Valid) (hc : |χ| ≤ 1) (P n d) :
    ‖rows a χ P .direct n d‖ + ‖rows a χ P .reflected n d‖ ≤
      4*(‖P .direct n d‖ + ‖P .reflected n d‖) := by
  have h (i) : ‖rows a χ P i n d‖ ≤ 2*‖P i n d‖+2*‖P i.other n d‖ := by
    apply (norm_add_le ..).trans
    simp only [Pi.smul_apply,smul_eq_mul,norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (bounds ha hc i n).1 (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (bounds ha hc i n).2 (norm_nonneg _))
  exact (add_le_add (h .direct) (h .reflected)).trans_eq (by simp only [Channel.other]; ring)

lemma at_mean (hc : |χ| ≤ 1) (a P d) :
    ‖P .direct 0 d‖ + ‖P .reflected 0 d‖ ≤
      2*(‖rows a χ P .direct 0 d‖ + ‖rows a χ P .reflected 0 d‖) := by
  have h₁ : 2*P .direct 0 d =
      beta χ * rows a χ P .direct 0 d - rows a χ P .reflected 0 d := by
    simp [rows,diag,swap,Channel.other,beta]; ring
  have h₂ : 2*P .reflected 0 d =
      conj (beta χ)* rows a χ P .direct 0 d + rows a χ P .reflected 0 d := by
    simp [rows,diag,swap,Channel.other,beta]; ring
  have h := norm_sub_le (beta χ * rows a χ P .direct 0 d) (rows a χ P .reflected 0 d)
  have h' := norm_add_le (conj (beta χ)*rows a χ P .direct 0 d) (rows a χ P .reflected 0 d)
  rw [← h₁,norm_mul,norm_mul] at h
  rw [← h₂,norm_mul,norm_mul,Complex.norm_conj] at h'
  norm_num at h h'
  linarith only [h,h',norm_nonneg (rows a χ P .reflected 0 d),
    mul_le_mul_of_nonneg_right (Field.beta_cap hc) (norm_nonneg (rows a χ P .direct 0 d))]

lemma pair_lower (ha : a.Valid) (hc : |χ| ≤ 1) (P n d) :
    ‖P .direct n d‖ + ‖P .reflected n d‖ ≤
      cond a*(‖rows a χ P .direct n d‖ + ‖rows a χ P .reflected n d‖) := by
  by_cases hn : n = 0
  · subst n
    exact (at_mean hc ..).trans (mul_le_mul_of_nonneg_right (two_le ha) (by positivity))
  have h (i) : ‖P i n d‖ ≤ ‖rows a χ P i n d‖ + a.p*‖P i.other n d‖ := by
    have hh := norm_le_norm_sub_add (P i n d) (-(swap a χ i n*P i.other n d))
    rw [sub_neg_eq_add,norm_neg] at hh
    have hv := mix_range ha hn
    have hw : ‖swap a χ i n‖ ≤ a.p := by
      simp only [swap,hn,ite_false,Scaled.coeff_abs,norm_mul,Complex.norm_I,one_mul,
        Complex.norm_real,Real.norm_of_nonneg hv.1]
      exact hv.2
    simp only [rows,diag,hn,ite_false,one_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact hh.trans (add_le_add le_rfl ((norm_mul ..).le.trans
      (mul_le_mul_of_nonneg_right hw (norm_nonneg _))))
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (show (1-a.p)⁻¹ ≤ cond a from le_add_of_nonneg_left zero_le_two) (by positivity))
  rw [le_inv_mul_iff₀ (sub_pos.mpr ha.p_lt_one)]
  have h₁ := h .direct
  have h₂ := h .reflected
  simp only [Channel.other] at h₁ h₂
  linarith only [h₁,h₂]

end Spin
end DelayedHopf
