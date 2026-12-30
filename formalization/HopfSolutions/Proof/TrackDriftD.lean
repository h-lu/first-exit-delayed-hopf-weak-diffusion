module

public import HopfSolutions.Proof.TrackCubicD

/-! Differentiating every row of the projected right-hand side along a common ray. -/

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

variable {Y Z : ℝ → Jet}

def linear (b : Coeff) (z : ℂ) (u w : Jet) : Jet :=
  fun i n d => -b.heat i n * w i n d + b.variation z u w i n d

lemma Rows.driftD (hh : Rows (Icc x z.re) Y Z) (b : Coeff) (v : ℂ) (hr : r ∈ Icc x z.re)
    (i n d) :
    HasDerivWithinAt (fun t => drift b (along z v t) (Y t) i n d)
      (linear b (along z v r) (Y r) (Z r) i n d + v * b.timePart (Y r) i n d)
        (Icc x z.re) r := by
  have ht (k : ℕ) : HasDerivWithinAt (fun t => Y t i n k) (Z r i n k) (Icc x z.re) r :=
    (hh i k).deriv n r hr
  have hc := hh.cubicD (convex_Icc ..) hr i n d
  have ha := (ht d).const_mul (-b.heat i n)
  by_cases hd : d ≤ b.m
  · have hg : HasDerivWithinAt (fun t => b.diag (along z v t) i n)
        (b.time i n*v) (Icc x z.re) r :=
      (((along_deriv ..).const_mul (b.time i n)).const_add (b.value i n)).hasDerivWithinAt
    have hb := (((((hg.mul (ht d)).add ((ht (d+1)).const_mul (b.first i n d))).add
      ((ht (d+2)).const_mul (b.second i n d))).add (hc.const_mul (b.cub i n))).add_const
        (if n = 0 then b.feed i d else 0))
    simp only [drift,linear,Coeff.load,Coeff.timePart,Coeff.variation,truncate,ite_eq_left hd,
      Coeff.mix]
    convert ha.add hb using 1
    ring
  simp only [drift,linear,Coeff.load,Coeff.timePart,Coeff.variation,truncate,
    ite_eq_right hd,mul_zero,add_zero]
  exact ha

lemma linear_sub (b : Coeff) (z : ℂ) {l : Jet} (hu : Lines u) (hw : Lines w) (hl : Lines l) :
    linear b z u (w-l) = linear b z u w - linear b z u l := by
  funext i n d
  simp only [linear,← b.var_sub _ hu hw hl,Pi.sub_apply,mul_sub]
  abel

lemma linear_smul (b : Coeff) (z t : ℂ) (hu : Lines u) (hw : Lines w) :
    linear b z u (t • w) = t • linear b z u w := by
  funext i n d
  simp only [linear,b.var_smul _ t hu hw,Pi.smul_apply,smul_eq_mul]; ring

lemma Regular.drift_deriv (hs : Back a x y S) (h : Size a x y b c K)
    (hu : Regular a x b S U V) (hh : Smooth S U)
    (hz : z ∈ S) (hv : Slope a v) (hr : r ∈ Icc x z.re) (i n d) :
    let w := along z v r
    HasDerivWithinAt (fun t => drift b (along z v t) (U (along z v t)) i n d)
      (linear b w (U w) (direction a b U V v w) i n d + v * b.timePart (U w) i n d)
        (Icc x z.re) r :=
  (hu.rows hs h hh hz hv).driftD b v hr i n d

end Tracks
end DelayedHopf
