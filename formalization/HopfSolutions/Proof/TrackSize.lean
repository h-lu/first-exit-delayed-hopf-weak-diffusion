module

public import HopfSolutions.Proof.TrackSizing

/-! The fixed-parameter coefficient bounds for the exact swept equation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Tracks

open Passage Cells

variable {a : Data} {x y s r k c L M C D : ℝ} {v q z : ℂ} {f g : ℂ → ℂ}
variable {i : Channel} {n : ℤ} {d m : ℕ} {u w : Jet} {U V : ℂ → Jet} {S : Set ℂ}
variable {P : Problem}
variable {η χ A E : ℝ} {X : Space} {F : Trace}
variable {b : Coeff} {K : ℝ}

def group (n : ℤ) : ℤ := if n = 0 then 0 else 1

lemma group_mem (n : ℤ) : group n = 0 ∨ group n = 1 := by unfold group; split <;> simp

lemma group_velocity (a : Data) (i n) : velocity a i (group n) = velocity a i n := by
  by_cases h : n = 0 <;> simp [h,group,velocity]

lemma freq_nat (n : ℤ) : ‖(n:ℂ)‖ ≤ freq n := by
  rw [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
  exact le_add_of_nonneg_left zero_le_one

theorem sized (ha : a.Valid) (he : 0 < η) (hn : 0 < N a η)
    (χ : ℝ) (X : Space) (m : ℕ) (x y : ℝ) :
    ∃ c K, Size a x y (params a η χ X m) c K := by
  let b := params a η χ X m
  obtain ⟨c,hc,hq⟩ := low_heat ha he hn χ X m
  obtain ⟨M,hM,h⟩ := mass_bound b
  obtain ⟨C,hC⟩ := (compact_triangle ha x y).exists_bound_of_continuousOn
    (f := fun z : ℂ => z) continuousOn_id
  let K := 1+M+M*|C|
  have hk : 1+M ≤ K := le_add_of_nonneg_right (by positivity)
  have hm : M ≤ K := le_trans (le_add_of_nonneg_left zero_le_one) hk
  have hu (i : Channel) (n : ℤ) := h i _ 0 (group_mem n) (Nat.zero_le _)
  have hv (i : Channel) (n : ℤ) : ‖b.value i n‖ ≤ M ∧ ‖b.time i n‖ ≤ M ∧ ‖b.cub i n‖ ≤ M := by
    have hh := hu i n
    simpa only [b,params,group_velocity] using And.intro hh.1
      (And.intro hh.2.1 hh.2.2.2.2.1)
  refine ⟨c,K,ha,hc,hM.trans_le hm,hq,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i n
    have h1 : b.heat i n = 1+(b.heat i 1-1)*(n:ℂ)^2 := by simp [b,params]; ring
    change ‖b.heat i n‖ ≤ _
    rw [h1]
    apply (norm_add_le ..).trans
    rw [norm_one,norm_mul,norm_pow]
    have h2 := (h i 1 0 (Or.inr rfl) (Nat.zero_le _)).2.2.2.2.2.2
    have h3 : ‖(n:ℂ)‖^2 ≤ freq n^2 := by gcongr; exact freq_nat n
    linarith only [mul_le_mul h2 h3 (sq_nonneg _) hM.le,
      mul_le_mul_of_nonneg_right hk (sq_nonneg (freq n)),one_le_pow₀ (n := 2) (freq_one n)]
  · intro z hz i n
    unfold Coeff.diag
    apply (norm_add_le ..).trans
    rw [norm_mul]
    have h1 : ‖z‖ ≤ |C| := (hC z hz).trans (le_abs_self _)
    unfold K
    exact add_le_add ((hv i n).1.trans (le_add_of_nonneg_left zero_le_one))
      (mul_le_mul (hv i n).2.1 h1 (norm_nonneg _) hM.le)
  · exact fun i n => (hv i n).2.1.trans hm
  · intro i n d hd
    have h1 : b.first i n d = b.first i 1 d * (n:ℂ) := by simp [b,params]; ring
    change ‖b.first i n d‖ ≤ _
    rw [h1,norm_mul]
    exact mul_le_mul ((h i 1 d (Or.inr rfl) hd).2.2.1.trans hm)
      (freq_nat n) (norm_nonneg _) (hM.le.trans hm)
  · intro i n d hd
    have h1 := (h i _ d (group_mem n) hd).2.2.2.1.trans hm
    simpa only [b,params,group_velocity] using h1
  · exact fun i n => (hv i n).2.2.trans hm
  exact fun i d hd => (h i 0 d (Or.inl rfl) hd).2.2.2.2.2.1.trans hm

end Tracks
end DelayedHopf
