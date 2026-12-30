module

public import HopfSolutions.Proof.TrackStability

/-! Exact time increments and the Taylor remainder of the entire projected load. -/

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
variable {G H : ℂ → Jet} {t : ℝ}
variable {R W R' : ℂ → Jet} {δ J : ℝ}

variable {l : Jet}

lemma Coeff.load_inc (b : Coeff) (z : ℂ) (u : Jet) (δ : ℝ) :
    b.load (up δ z) u = b.load z u + (δ:ℂ) • Complex.I • b.timePart u := by
  funext i n d
  by_cases hd : d ≤ b.m
  · simp only [Coeff.load,Coeff.timePart,truncate,ite_eq_left hd,Coeff.mix,
      Coeff.diag,Pi.add_apply,Pi.smul_apply,smul_eq_mul,up]
    ring
  simp [load,timePart,truncate,hd]

lemma Coeff.load_rest (b : Coeff) (z : ℂ) (u w l : Jet) :
    b.load z u - b.load z w - b.variation z w l =
      truncate b.m (b.mix z (u-w-l) (cubic u-cubic w-tangent w l)) := by
  rw [← b.mix_sub,← b.mix_sub]
  funext i n d
  by_cases hd : d ≤ b.m <;> simp [load,variation,truncate,hd]

lemma Coeff.time_sub (b : Coeff) (u w : Jet) :
    b.timePart u - b.timePart w = b.timePart (u-w) := by
  funext i n d
  by_cases hd : d ≤ b.m <;> simp [timePart,truncate,hd,mul_sub]

lemma Coeff.expansion (b : Coeff) (z : ℂ) (δ : ℝ) (hu : Lines u) (hw : Lines w) :
    b.load (up δ z) l - b.load z u -
      (δ:ℂ) • (b.variation z u w + Complex.I • b.timePart u) =
        truncate b.m (b.mix z (l-u-(δ:ℂ) • w) (cubic l-cubic u-tangent u ((δ:ℂ) • w))) +
          (δ:ℂ) • Complex.I • b.timePart (l-u) := by
  rw [← b.load_rest,b.load_inc,smul_add,b.var_smul _ _ hu hw,← b.time_sub,smul_sub,smul_sub]
  abel

namespace Size
variable (h : Size a x y b c K)
include h

lemma increment (hz : z ∈ triangle a x y) (hu : Bound u A) (hw : Bound w A)
    (he : Bound (u-w) M) (δ : ℝ) (i n d) :
    ‖b.load (up δ z) u i n d - b.load z w i n d‖ ≤
      (factor K A b.m*M+K*A*|δ|) * freq n * sqTail n := by
  rw [b.load_inc]
  simp only [Pi.add_apply,add_sub_right_comm]
  have ht := (((h.time_bound hu).smul Complex.I).smul (δ:ℂ)) i n d
  rw [Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,one_mul] at ht
  apply ((norm_add_le ..).trans (add_le_add (h.load_diff hz hu hw he i n d) ht)).trans
  have := h.pos
  have := hu.nn
  have := sqTail_pos n
  linarith only [le_mul_of_one_le_right (show 0 ≤ |δ| * (K*A)*sqTail n by positivity) (freq_one n)]

def secondFee (K A D : ℝ) (m : ℕ) := K*(3*fee m*A*D^2+D)

omit h in
lemma secondFee_nn (hk : 0 < K) (hA : 0 ≤ A) (hD : 0 ≤ D) (m : ℕ) :
    0 ≤ secondFee K A D m := by
  have := fee_pos m
  unfold secondFee
  positivity

lemma remainder (hz : z ∈ triangle a x y) (hu : Bound u A) (hw : Bound w A)
    (hl : Lines l) (he : Bound (u-w) (D*|δ|)) (hd : 0 ≤ D)
    (hm : Bound (u-w-(δ:ℂ) • l) M) (i n d) :
    ‖b.load (up δ z) u i n d - b.load z w i n d -
      (δ:ℂ) * (b.variation z w l i n d + Complex.I * b.timePart w i n d)‖ ≤
        (factor K A b.m*M+secondFee K A D b.m*δ^2)*freq n*sqTail n := by
  change ‖(b.load (up δ z) u - b.load z w -
    (δ:ℂ) • (b.variation z w l + Complex.I • b.timePart w)) i n d‖ ≤ _
  rw [b.expansion z δ hw.lines hl]
  have ht := (((h.time_bound he).smul Complex.I).smul (δ:ℂ)) i n d
  rw [Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,one_mul] at ht
  have hp := hu.nn
  have hK := h.pos
  have hM := hm.nn
  have hN := sqTail_pos n
  have hF := fee_pos b.m
  have hx : ‖truncate b.m (b.mix z (u-w-(δ:ℂ) • l)
      (cubic u-cubic w-tangent w ((δ:ℂ) • l))) i n d‖ ≤
      (3*K*freq n*M+K*(3*fee b.m*A^2*M+3*fee b.m*A*(D*|δ|)^2))*sqTail n := by
    by_cases hh : d ≤ b.m
    · rw [truncate,ite_eq_left hh]
      exact h.combine hz hh hm (cubic_quadratic hu hw (hl.smul δ) he hm hh i n)
    rw [truncate,ite_eq_right hh,norm_zero]
    have := freq_pos n
    positivity
  simp only [Pi.add_apply]
  apply ((norm_add_le ..).trans (add_le_add hx ht)).trans
  rw [mul_pow D,sq_abs,show |δ| * (K*(D*|δ|)) = K*D*δ^2 by rw [← sq_abs δ]; ring]
  unfold factor secondFee
  linarith only [le_mul_of_one_le_right (show 0 ≤
    (K*(3*fee b.m*A^2*M+3*fee b.m*A*(D^2*δ^2)) + K*D*δ^2)*sqTail n by positivity)
      (freq_one n)]
end Size

end Tracks
end DelayedHopf
