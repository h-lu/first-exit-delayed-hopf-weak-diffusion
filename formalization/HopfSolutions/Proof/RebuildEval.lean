module

public import HopfSolutions.Proof.GrowthContinue

/-! Evaluation in the real displacement and exponential Taylor tails for the exact spatial characters. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Rebuild

open Growth Tracks Passage Spectral Wiener Cells

variable {a : Data} {b : Setup} {η χ r R Z x y t s A B C D K : ℝ}
variable {m d k : ℕ} {i : Channel} {n j : ℤ} {X : Space} {P Q : ℕ → ℂ}
variable {p q : ℤ → ℂ} {u v : Jet} {J W : ℂ → Jet} {z w : ℂ}

def eval (m : ℕ) (Z : ℝ) (P : ℕ → ℂ) :=
  ∑ d ∈ Finset.range (m+1), P d * (Z:ℂ)^d

lemma eval_add (m Z) (P Q : ℕ → ℂ) :
    eval m Z (P+Q) = eval m Z P + eval m Z Q := by simp [eval,add_mul,Finset.sum_add_distrib]

lemma eval_smul (m Z) (c : ℂ) (P : ℕ → ℂ) :
    eval m Z (c • P) = c * eval m Z P := by simp [eval,Finset.mul_sum,mul_assoc]

lemma eval_le (h : |Z| ≤ r) (m P) : ‖eval m Z P‖ ≤ pnorm m r P := by
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro d _
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h _) (norm_nonneg _)

lemma eval_deriv (h : P (m+1) = 0) (Z : ℝ) :
    HasDerivAt (fun x => eval m x P) (eval m Z (gradient P)) Z := by
  have he (j : ℕ) := (((hasDerivAt_id' Z).ofReal_comp.pow j).const_mul (P j))
  convert HasDerivAt.fun_sum (u := Finset.range (m+1)) (fun j _ => he j) using 1
  · rfl
  unfold eval
  rw [Finset.sum_range_succ' (fun j => P j * ((j:ℂ)*(Z:ℂ)^(j-1)*((1:ℝ):ℂ))),
    Finset.sum_range_succ]
  simp only [gradient,h,mul_zero,zero_mul,Nat.cast_zero,add_zero,Nat.succ_sub_one,
    Complex.ofReal_one,mul_one,Nat.cast_succ]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma char_series (X : Space) (j : ℤ) (Z : ℝ) :
    HasSum (fun d => charTaylor X j d*(Z:ℂ)^d) (fourier j (X+(Z:Space))) := by
  rw [Band.wave_add,Band.wave_real,Complex.exp_eq_exp_ℂ]
  have ht := NormedSpace.expSeries_div_hasSum_exp (((j:ℝ)*Z:ℝ)*Complex.I)
  apply (ht.mul_left (fourier j X)).congr_fun
  intro d
  rw [charTaylor,Complex.ofReal_mul,Complex.ofReal_intCast,
    show (j:ℂ)*Z*Complex.I = Complex.I*j*Z by ring,mul_pow]
  ring

lemma tail (h : HasSum (fun d => P d*(Z:ℂ)^d) z) (hR : |Z| ≤ R/2)
    (hu : ∀ d, ‖P d‖*R^d ≤ A) (m : ℕ) :
    ‖eval m Z P - z‖ ≤ A*(1/2)^m := by
  have hs := (hasSum_nat_add_iff' (m+1)).mpr h
  rw [norm_sub_rev]
  have hh := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (A*(1/2)^(m+1))
  apply le_trans _ (show A*(1/2)^(m+1)*(1-1/2:ℝ)⁻¹ ≤ A*(1/2)^m by rw [pow_succ]; exact le_of_eq (by ring))
  apply hs.norm_le_of_bounded hh
  intro d
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg Z) hR _) (norm_nonneg _)).trans
  rw [div_eq_mul_one_div R,mul_pow,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (hu _) (by positivity)).trans_eq
  rw [Nat.add_comm d,pow_add,mul_assoc]

lemma char_tail (hR : |Z| ≤ R/2) (X : Space) (j : ℤ) (m : ℕ) :
    ‖eval m Z (charTaylor X j) - fourier j (X+(Z:Space))‖ ≤ Real.exp (R*|(j:ℝ)|)*(1/2)^m :=
  tail (char_series X j Z) hR
    (fun d => Section.character_bound X j d (by linarith [abs_nonneg Z])) m

end Rebuild
end DelayedHopf
