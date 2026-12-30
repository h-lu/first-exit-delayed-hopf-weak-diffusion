module

public import HopfSolutions.Proof.TrackDriftD

/-! The Cauchy–Riemann defect satisfies exactly the homogeneous linearization along the original rays. -/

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

def defect (a : Data) (b : Coeff) (U V : ℂ → Jet) (z : ℂ) : Jet := fun i n d =>
  grad a b U V z i n d Complex.I - Complex.I * grad a b U V z i n d 1

lemma defect_entry (a : Data) (b : Coeff) (U V : ℂ → Jet) (z : ℂ) (i n d) :
    defect a b U V z i n d = velocity a i n * V z i n d - Complex.I * drift b z (U z) i n d := by
  rw [defect,grad,differential_vertical,differential_real]
  have he : velocity a i n = 1 + Complex.I * (velocity a i n).im := by
    by_cases hn : n = 0
    · cases i <;> simp [velocity,hn,Channel.coeff]; ring
    simp [velocity,hn]
  conv_rhs => lhs; lhs; rw [he]
  ring

lemma defect_ray (ha : a.Valid) (b : Coeff) (U V : ℂ → Jet) (z : ℂ) (hv : Slope a v) :
    defect a b U V z = v • V z - Complex.I • direction a b U V v z := by
  funext i n d
  simp only [defect_entry,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,direction,grad,
    differential_apply,cross_apply,hv.1,Complex.ofReal_one]
  have e (w : ℂ) (hw : Slope a w) : 1 + Complex.I * w.im = w := by
    apply Complex.ext <;> simp [hw.1]
  have h₁ := congrArg (· * V z i n d) (e (velocity a i n) (velocity_slope ha i n))
  have h₂ := congrArg (· * V z i n d) (e v hv)
  push_cast
  linear_combination h₂ - h₁

lemma Regular.defect_good (hs : Back a x y S) (h : Size a x y b c K)
    (hu : Regular a x b S U V) (hh : Smooth S U) : Good S (defect a b U V) := by
  obtain ⟨D,hD,hd⟩ := (h.drift_good hs hu.good hh).bounded
  obtain ⟨M,hM,hm⟩ := hu.var.bounded
  refine ⟨fun i n d => ?_,2*M+D,by positivity,fun z hz i n d => ?_⟩
  · simp_rw [defect_entry]
    exact (continuousOn_const.mul (hu.var.cont i n d)).sub
      (continuousOn_const.mul (drift_cont b hu.good i n d))
  rw [defect_entry,add_mul,mul_assoc]
  apply (norm_sub_le ..).trans
  rw [norm_mul,norm_mul,Complex.norm_I,one_mul]
  exact add_le_add (mul_le_mul ((velocity_slope h.valid i n).bound h.valid)
    (hm z hz i n d) (norm_nonneg _) zero_le_two) (hd z hz i n d)

theorem Regular.defect_evolves (hs : Back a x y S) (h : Size a x y b c K)
    (hu : Regular a x b S U V) (hh : Smooth S U) (hz : z ∈ S)
    (hr : r ∈ Icc x z.re) (i n d) :
    let w := along z (velocity a i n)
    HasDerivWithinAt (fun s => defect a b U V (w s) i n d)
      (linear b (w r) (U (w r)) (defect a b U V (w r)) i n d) (Icc x z.re) r := by
  let v := velocity a i n
  let t := along z v r
  have hv : Slope a v := velocity_slope h.valid i n
  have ht : t ∈ S := hs.stays hz hv hr
  have he := hu.good.lines ht
  have hl := hu.var.lines ht
  have hj : Lines (direction a b U V v t) :=
    fun i k => ((hu.rows hs h hh hz hv i k).sum hr).2
  have hd := hu.drift_deriv hs h hh hz hv hr i n d
  have hc := hu.vert z hz r hr i n d
  dsimp only at hd hc ⊢
  rw [defect_ray h.valid b U V t hv,linear_sub _ _ he (hl.smul v) (hj.smul _),
    linear_smul _ _ _ he hl,linear_smul _ _ _ he hj]
  simp_rw [defect_entry]
  convert (hc.const_mul v).sub (hd.const_mul Complex.I) using 1
  simp only [linear,variations,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,v]
  ring

end Tracks
end DelayedHopf
