module

public import HopfSolutions.Proof.ArcBasis

/-! Bounded Fourier multipliers and the inverse of n²−1 on the high odd modes. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


variable {c : ℤ → ℂ} {M : ℝ} {u v : Modes}

lemma multiplier_sum (h : ∀ i, ‖c i‖ ≤ M) (u : Modes) :
    Summable (fun i => c i*u i) := by
  apply ((mass u).summable.mul_left M).of_norm_bounded
  intro i
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)

def diag (c : ℤ → ℂ) (M : ℝ) (h : ∀ i, ‖c i‖ ≤ M) : Modes →L[ℂ] Modes :=
  LinearMap.mkContinuous
    { toFun := fun u => pack (multiplier_sum h u)
      map_add' := fun u v => ext (fun i => mul_add _ _ _)
      map_smul' := fun z u => ext (fun i => mul_left_comm _ _ _) } M
    (fun u => norm_le_of_sum ((mass u).mul_left M) fun i => by
      change ‖c i*u i‖ ≤ M*‖u i‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _))

lemma diag_apply (h : ∀ i, ‖c i‖ ≤ M) (u : Modes) (i : ℤ) :
    diag c M h u i = c i*u i := rfl

lemma diag_norm (h : ∀ i, ‖c i‖ ≤ M) (u : Modes) :
    ‖diag c M h u‖ ≤ M*‖u‖ := by
  apply norm_le_of_sum ((mass u).mul_left M)
  intro i
  rw [diag_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)

def keep (S : Set ℤ) := diag (fun i => if i ∈ S then 1 else 0) 1
  (fun i => by split <;> simp)

lemma keep_apply (S : Set ℤ) (u : Modes) (i : ℤ) :
    keep S u i = if i ∈ S then u i else 0 := by
  rw [keep,diag_apply]
  split <;> simp

lemma keep_norm (S : Set ℤ) (u : Modes) : ‖keep S u‖ ≤ ‖u‖ := by
  apply lp.norm_mono one_ne_zero
  intro i
  rw [keep_apply]
  split <;> simp

def P := keep {i | |i| = 1}
def high := keep {i | 3 ≤ |i|}
def invWeight (i : ℤ) : ℂ := if 3 ≤ |i| then ((i:ℂ)^2-1)⁻¹ else 0

lemma invWeight_bound (i : ℤ) : ‖invWeight i‖ ≤ 1/8 := by
  rw [invWeight]
  split_ifs with h
  · have hh : (3:ℝ) ≤ |(i:ℝ)| := by exact_mod_cast h
    have hv : 8 ≤ (i:ℝ)^2-1 := by nlinarith [sq_abs (i:ℝ)]
    rw [norm_inv,show (i:ℂ)^2-1 = (((i:ℝ)^2-1:ℝ):ℂ) by push_cast; rfl,
      Complex.norm_real,Real.norm_eq_abs,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (hv.trans (le_abs_self _))
  rw [norm_zero]; norm_num

def Q := diag invWeight (1/8) invWeight_bound

lemma P_apply (u : Modes) (i : ℤ) : P u i = if |i| = 1 then u i else 0 :=
  by simp [P,keep_apply]
lemma high_apply (u : Modes) (i : ℤ) : high u i = if 3 ≤ |i| then u i else 0 :=
  by simp [high,keep_apply]
lemma Q_apply (u : Modes) (i : ℤ) : Q u i = invWeight i*u i := rfl

lemma P_norm (u : Modes) : ‖P u‖ ≤ ‖u‖ := keep_norm ..
lemma high_norm (u : Modes) : ‖high u‖ ≤ ‖u‖ := keep_norm ..
lemma Q_norm (u : Modes) : ‖Q u‖ ≤ 1/8*‖high u‖ := by
  have h : Q u = Q (high u) := by
    apply ext
    intro i
    rw [Q_apply,Q_apply,invWeight,high_apply]
    split <;> simp
  rw [h]
  exact diag_norm invWeight_bound (high u)

lemma Q_e : Q e = 0 := by
  apply ext
  intro i
  rw [Q_apply,e,twin_apply one_pos,invWeight,zero_apply]
  split_ifs <;> first | omega | simp

lemma Q_e₃ : Q e₃ = (1/8:ℂ) • e₃ := by
  apply ext
  intro i
  rw [Q_apply,smul_apply,e₃,twin_apply (by norm_num : (0:ℤ)<3),invWeight]
  split_ifs with h h'
  · rcases le_total 0 i with hi|hi
    · rw [abs_of_nonneg hi] at h'
      norm_num [h']
    rw [abs_of_nonpos hi] at h'
    have he : i = -3 := by omega
    norm_num [he]
  all_goals first | omega | simp

end Arc
end DelayedHopf
