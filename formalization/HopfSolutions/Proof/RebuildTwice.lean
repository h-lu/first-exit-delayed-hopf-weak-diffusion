module

public import HopfSolutions.Proof.RebuildSpatial

/-! Two classical derivatives in the physical space variable for a jet with four powers of angular decay. -/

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
variable {N₀ : ℤ} {F G H : ℕ → ℤ → ℂ}

def moments (k : ℕ) (F : ℕ → ℤ → ℂ) :=
  ∀ d, Summable (fun n => freq n^k * ‖F d n‖)

lemma data_moments (h : Gain 2 u A) (i) : moments 2 (line u i) := by
  intro d
  exact (sqTail_sum.mul_left A).of_nonneg_of_le (fun n => by positivity) (fun n => h i n d)

lemma moments.lower (hf : moments k F) {l : ℕ} (hl : l ≤ k) : moments l F := by
  intro d
  apply (hf d).of_nonneg_of_le (fun n => mul_nonneg (pow_pos (freq_pos n) _).le (norm_nonneg _))
  exact fun n => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (freq_one n) hl) (norm_nonneg _)

lemma moments.sum (hf : moments k F) (d : ℕ) : Summable (F d) := by
  apply Summable.of_norm
  simpa using hf.lower (Nat.zero_le k) d

lemma angle_bound (N₀ : ℤ) (p : ℤ → ℂ) (k : ℕ) (n : ℤ) :
    freq n^k * ‖angle N₀ p n‖ ≤ (freq n^(k+1)*‖p n‖)*‖(N₀:ℂ)‖ := by
  rw [angle,norm_mul,norm_mul,norm_mul,Complex.norm_I,one_mul,pow_succ]
  have ht := freq_pos n
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (freq_nat n) (norm_nonneg _)) (norm_nonneg _))
      (pow_pos ht k).le).trans_eq (by ring)

lemma moments.angular (hf : moments (k+1) F) (N₀ : ℤ) :
    moments k (fun d => angle N₀ (F d)) := by
  intro d
  apply ((hf d).mul_right ‖(N₀:ℂ)‖).of_nonneg_of_le _
    (angle_bound N₀ (F d) k)
  intro n; exact mul_nonneg (pow_pos (freq_pos n) _).le (norm_nonneg _)

lemma moments.next (hf : moments (k+1) F) (N₀ : ℤ) : moments k (spaceD N₀ F) := by
  intro d
  have hs := (hf.angular N₀ d).add ((hf.lower (Nat.le_succ k) (d+1)).mul_right ‖(d:ℂ)+1‖)
  apply hs.of_nonneg_of_le (fun n => mul_nonneg (pow_pos (freq_pos n) _).le (norm_nonneg _))
  intro n
  rw [spaceD,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  apply (mul_le_mul_of_nonneg_left (norm_add_le ..) (pow_pos (freq_pos n) _).le).trans_eq
  rw [norm_mul]
  ring

lemma moments.deriv (hf : moments (k+1) F) (he : ShortRows m F) (N₀ X Z) :
    HasDerivAt (fun r => value m N₀ X r F) (value m N₀ X Z (spaceD N₀ F)) Z :=
  value_d hf.sum (hf.angular N₀).sum he X Z

theorem smooth (hf : moments 2 F) (he : ShortRows m F) (N₀ X) :
    ContDiff ℝ 2 (fun Z => value m N₀ X Z F) ∧
      iteratedDeriv 2 (fun Z => value m N₀ X Z F) =
        fun Z => value m N₀ X Z (spaceD N₀ (spaceD N₀ F)) := by
  have h₁ := hf.deriv he N₀ X
  have h₂ := (hf.next N₀).deriv (finite_next he N₀) N₀ X
  have e₁ := funext fun Z => (h₁ Z).deriv
  have e₂ := funext fun Z => (h₂ Z).deriv
  constructor
  · apply (contDiff_succ_iff_deriv (n := 1)).mpr
    refine ⟨fun Z => (h₁ Z).differentiableAt,by simp,?_⟩
    rw [e₁,contDiff_one_iff_deriv,e₂]
    refine ⟨fun Z => (h₂ Z).differentiableAt,?_⟩
    have hs := ((hf.next N₀).next N₀).sum
    unfold value eval
    apply continuous_finsetSum
    intro d _
    apply Continuous.mul _ (by fun_prop)
    apply continuous_tsum (u := (fun n => ‖spaceD N₀ (spaceD N₀ F) d n‖)) _ (hs d).norm
    · intro n Z; simp
    · intro n
      exact (continuous_iff_continuousAt.mpr (fun Z =>
        (phase_d N₀ X Z n).continuousAt)).mul continuous_const
  rw [show (2:ℕ) = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one,e₁,e₂]

end Rebuild
end DelayedHopf
