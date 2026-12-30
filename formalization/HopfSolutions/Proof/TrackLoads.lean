module

public import HopfSolutions.Proof.TrackSize

/-! Local Lipschitz estimates for the polynomial system and its linearization. -/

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

variable {l u' w' : Jet}

lemma Coeff.mix_sub (b : Coeff) (z : ℂ) (u w u' w' : Jet) :
    b.mix z u w - b.mix z u' w' = b.mix z (u-u') (w-w') := by
  funext i n d
  simp only [Coeff.mix,Pi.sub_apply,mul_sub]; abel

lemma Coeff.mix_smul (b : Coeff) (z t : ℂ) (u w : Jet) :
    b.mix z (t • u) (t • w) = t • b.mix z u w := by
  funext i n d
  simp only [Coeff.mix,Pi.smul_apply,smul_eq_mul]; ring

lemma Coeff.mix_cont (b : Coeff) (hu : Good S U) (hv : ∀ i n d, ContinuousOn
    (fun z => V z i n d) S) (i n d) :
    ContinuousOn (fun z => b.mix z (U z) (V z) i n d) S := by
  exact (((ContinuousOn.mul (by unfold Coeff.diag; fun_prop) (hu.cont i n d)).add
    (continuousOn_const.mul (hu.cont i n (d+1)))).add
      (continuousOn_const.mul (hu.cont i n (d+2)))).add (continuousOn_const.mul (hv i n d))

lemma Coeff.load_cont (b : Coeff) (hu : Good S U) (i n d) :
    ContinuousOn (fun z => b.load z (U z) i n d) S := by
  by_cases hd : d ≤ b.m
  · simp only [load,truncate,ite_eq_left hd]
    exact (b.mix_cont (V := fun z => cubic (U z)) hu (cont_triple hu hu hu) i n d).add
      continuousOn_const
  simp only [load,truncate,ite_eq_right hd]
  exact continuousOn_const

lemma Coeff.variation_cont (b : Coeff) (hu : Good S U) (hv : Good S V) (i n d) :
    ContinuousOn (fun z => b.variation z (U z) (V z) i n d) S := by
  by_cases hd : d ≤ b.m
  · simp only [variation,truncate,ite_eq_left hd]
    exact b.mix_cont (V := fun z => tangent (U z) (V z)) hv (cont_tangent hu hv) i n d
  simp only [variation,truncate,ite_eq_right hd]
  exact continuousOn_const

lemma Coeff.time_cont (b : Coeff) (hu : Good S U) (i n d) :
    ContinuousOn (fun z => b.timePart (U z) i n d) S := by
  by_cases hd : d ≤ b.m
  · simp only [timePart,truncate,ite_eq_left hd]
    exact continuousOn_const.mul (hu.cont i n d)
  simp only [timePart,truncate,ite_eq_right hd]
  exact continuousOn_const

def factor (K A : ℝ) (m : ℕ) := K*(3+3*fee m*A^2)

lemma factor_pos (hK : 0 < K) (A : ℝ) (m : ℕ) : 0 < factor K A m := by
  have := fee_pos m
  unfold factor; positivity

namespace Size
variable (h : Size a x y b c K)
include h

lemma combine (hz : z ∈ triangle a x y) (hd : d ≤ b.m)
    (hu : Bound u D) (hw : ‖w i n d‖ ≤ M*sqTail n) :
    ‖b.mix z u w i n d‖ ≤ (3*K*freq n*D + K*M)*sqTail n := by
  have hp := h.pos
  have hD := hu.nn
  have hn := sqTail_pos n
  have hf := freq_one n
  have hl := le_mul_of_one_le_right hp.le hf
  have hF := hp.trans_le hl
  have hh {t r : ℂ} (h₁ : ‖t‖ ≤ K*freq n) (h₂ : ‖r‖ ≤ D*sqTail n) :
      ‖t*r‖ ≤ K*freq n*(D*sqTail n) := by
    rw [norm_mul]
    exact mul_le_mul h₁ h₂ (norm_nonneg _) hF.le
  have h3 := bound_three (hh ((h.diag z hz i n).trans hl) (hu i n d))
    (hh (h.first i n d hd) (hu i n (d+1))) (hh ((h.second i n d hd).trans hl) (hu i n (d+2)))
  unfold Coeff.mix
  rw [show (3*K*freq n*D+K*M)*sqTail n = K*freq n*(D*sqTail n) + K*freq n*(D*sqTail n)
    + K*freq n*(D*sqTail n) + K*(M*sqTail n) by ring]
  apply (norm_add_le ..).trans
  exact add_le_add h3 ((norm_mul ..).le.trans (mul_le_mul (h.cub i n) hw (norm_nonneg _) hp.le))

lemma controlled (hz : z ∈ triangle a x y) (hd : d ≤ b.m)
    (hu : Bound u D) (hw : ‖w i n d‖ ≤ 3*fee b.m*A^2*D*sqTail n) :
    ‖b.mix z u w i n d‖ ≤ factor K A b.m*freq n*D*sqTail n := by
  apply (h.combine hz hd hu hw).trans
  apply mul_le_mul_of_nonneg_right _ (sqTail_pos _).le
  have := h.pos
  have := hu.nn
  have := fee_pos b.m
  unfold factor
  linarith only [le_mul_of_one_le_right
    (show 0 ≤ K*(3*fee b.m*A^2*D) by positivity) (freq_one n)]

lemma load_diff (hz : z ∈ triangle a x y)
    (hu : Bound u A) (hw : Bound w A) (he : Bound (u-w) D) (i n d) :
    ‖b.load z u i n d - b.load z w i n d‖ ≤ factor K A b.m*freq n*D*sqTail n := by
  by_cases hd : d ≤ b.m
  · simp only [Coeff.load,truncate,ite_eq_left hd,add_sub_add_right_eq_sub]
    change ‖(b.mix z u (cubic u)-b.mix z w (cubic w)) i n d‖ ≤ _
    rw [Coeff.mix_sub]
    exact h.controlled hz hd he (A := A) (cubic_lip hu hw he hd i n)
  simp only [Coeff.load,truncate,ite_eq_right hd,sub_self,norm_zero]
  exact mul_nonneg (mul_nonneg (mul_pos (factor_pos h.pos ..) (freq_pos n)).le he.nn)
    (sqTail_pos n).le

lemma variation_bound (hz : z ∈ triangle a x y)
    (hu : Bound u A) (hw : Bound w D) (i n d) :
    ‖b.variation z u w i n d‖ ≤ factor K A b.m*freq n*D*sqTail n := by
  by_cases hd : d ≤ b.m
  · rw [Coeff.variation,truncate,ite_eq_left hd]
    exact h.controlled hz hd hw (tangent_bound hu hw hd i n)
  rw [Coeff.variation,truncate,ite_eq_right hd,norm_zero]
  exact mul_nonneg (mul_nonneg (mul_pos (factor_pos h.pos ..) (freq_pos n)).le hw.nn)
    (sqTail_pos n).le

end Size

end Tracks
end DelayedHopf
