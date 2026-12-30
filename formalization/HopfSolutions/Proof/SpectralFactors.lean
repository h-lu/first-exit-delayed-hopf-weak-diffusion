module

public import HopfSolutions.Proof.SpectralMismatch

/-! Bounds on the spatial derivative multipliers uniform in the lattice spacing and truncation degree. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Spectral

open Tracks Cells Wiener

variable {a : Data} {η r s t b A B C D R L : ℝ} {f g u v : ℤ → ℂ} {p q : ℤ → ℝ}
variable {X : Space} {i j n : ℤ} {m k d : ℕ} {w z : ℂ} {F : Trace}
variable {χ χ₀ : ℝ} {U V : ℂ → Jet} {i₀ : Channel} {x y : ℝ}

lemma norm_diff (ha : a.Valid) (η : ℝ) : ‖diff a η‖ = a.D * eps η * ‖a.Λ‖ := by
  have he : 0 ≤ eps η := by unfold eps; positivity
  rw [diff,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg ha.D_pos.le,Real.norm_of_nonneg he,mul_right_comm]

lemma diff_bound (ha : a.Valid) (hn : 0 < N a η) (hh : Late.normal a η) :
    ‖diff a η‖ * (N a η:ℝ) ≤ 2 * ‖a.Λ‖ ∧ ‖diff a η‖ ≤ 2 * ‖a.Λ‖ := by
  have hn' : (1:ℝ) ≤ N a η := by exact_mod_cast (show (1:ℤ) ≤ N a η by omega)
  have he : ‖diff a η‖ * (N a η:ℝ)^2 ≤ 2 * ‖a.Λ‖ := by
    rw [norm_diff ha,mul_right_comm]
    have h := hh.1
    unfold omega at h
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have ht := (mul_le_mul_of_nonneg_left (show (N a η:ℝ) ≤ (N a η:ℝ)^2 by nlinarith)
    (norm_nonneg (diff a η))).trans he
  exact ⟨ht,(le_mul_of_one_le_right (norm_nonneg _) hn').trans ht⟩

lemma cross_bound (ha : a.Valid) (hn : 0 < N a η) (hh : Late.normal a η) (n : ℤ) (d : ℕ) :
    ‖cross a η n d‖ ≤ 4*‖a.Λ‖ * freq n * 4^d := by
  have hp : (0:ℝ) < N a η := by exact_mod_cast hn
  have hd : (d:ℝ)+1 ≤ 4^d :=
    (show (d:ℝ)+1 ≤ 2^d by exact_mod_cast Nat.lt_two_pow_self (n := d)).trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num) d)
  have hu : ‖(d:ℂ)+1‖ ≤ 4^d :=
    (norm_add_le ..).trans (by simpa using hd)
  have ht := mul_le_mul (mul_le_mul (diff_bound ha hn hh).1 (freq_nat n) (norm_nonneg _)
    (by positivity)) hu (norm_nonneg _) (mul_nonneg (by positivity) (freq_pos n).le)
  rw [cross,norm_mul,norm_mul,norm_mul,norm_mul,norm_mul,Complex.norm_I,Complex.norm_intCast (N a η),
    abs_of_pos hp,show ‖(2:ℂ)‖ = 2 by norm_num]
  linarith only [ht]

lemma second_bound (ha : a.Valid) (hn : 0 < N a η) (hh : Late.normal a η) (n : ℤ) (d : ℕ) :
    ‖second a η d‖ ≤ 4*‖a.Λ‖ * freq n * 4^d := by
  have hd : (d:ℝ)+1 ≤ 2^d := by exact_mod_cast Nat.lt_two_pow_self (n := d)
  have hu : ‖(d:ℂ)+1‖ ≤ 2^d := (norm_add_le ..).trans (by simpa using hd)
  have hv : ‖(d:ℂ)+1+1‖ ≤ 2*2^d := (norm_add_le ..).trans (by
    rw [norm_one]; linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := d)])
  rw [second,norm_mul,norm_mul]
  apply (mul_le_mul (mul_le_mul (diff_bound ha hn hh).2 hu (norm_nonneg _) (by positivity))
    hv (norm_nonneg _) (by positivity)).trans
  rw [show (4:ℝ)^d = 2^d*2^d by rw [← mul_pow]; norm_num]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) (freq_one n)) (by positivity))
  exact le_of_eq (by ring)

end Spectral
end DelayedHopf
