module

public import HopfSolutions.Proof.TrackSeries

/-! Termwise derivative of the unaliased cubic along a fixed arbitrary ray. -/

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

variable {I : Set ℝ} {Y Z : ℝ → Jet}

lemma conv_add1 {f g p : ℤ → ℂ} (hf : Summable f) (hg : Summable g) (hp : Summable p) :
    conv (f+g) p = conv f p + conv g p := by
  exact congrArg (fun u : Modes => (u : ℤ → ℂ))
    (show Arc.mul (Arc.pack hf+Arc.pack hg) (Arc.pack hp) =
      Arc.mul (Arc.pack hf) (Arc.pack hp) + Arc.mul (Arc.pack hg) (Arc.pack hp)
      by rw [map_add]; rfl)

def Rows (I : Set ℝ) (Y Z : ℝ → Jet) := ∀ i d, Row I
  (fun t => line (Y t) i d) (fun t => line (Z t) i d)

lemma Rows.cubicD (hh : Rows I Y Z) (hs : Convex ℝ I) (hr : r ∈ I)
    (i n d) : HasDerivWithinAt (fun t => cubic (Y t) i n d) (tangent (Y r) (Z r) i n d) I r := by
  simp only [cubic_eq,tangent,triple,Pi.add_apply,← Finset.sum_add_distrib]
  refine HasDerivWithinAt.fun_sum (fun j _ => HasDerivWithinAt.fun_sum (fun k _ => ?_))
  have ht := hh i.other (d-j-k)
  have h₁ := hh i j
  have h₂ := hh i k
  have h := (((h₁.product h₂ hs).product ht hs).deriv n r hr)
  have ha := h₁.sum hr
  have hb := h₂.sum hr
  rw [conv_add1 (Wiener.conv_summable ha.2 hb.1) (Wiener.conv_summable ha.1 hb.2)
    (ht.sum hr).1] at h
  exact h

def direction (a : Data) (b : Coeff) (U V : ℂ → Jet) (v z : ℂ) : Jet :=
  fun i n d => grad a b U V z i n d v

lemma direction_bound (ha : a.Valid)
    (hd : Bound (drift b z (U z)) A) (hv : Bound (V z) M) (v : ℂ) :
    Bound (direction a b U V v z) (‖v‖*A+2*‖v‖*M) := by
  intro i n d
  rw [direction,grad,differential_apply,add_mul,mul_assoc ‖v‖ A,mul_assoc (2*‖v‖) M]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add (mul_le_mul (Complex.abs_re_le_norm _) (hd i n d) (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (cross_bound ha (velocity_slope ha ..) _) (hv i n d) (norm_nonneg _) (by positivity))

lemma Regular.rows (hs : Back a x y S) (h : Size a x y b c K)
    (hu : Regular a x b S U V) (hh : Smooth S U)
    (hz : z ∈ S) (hv : Slope a v) :
    Rows (Icc x z.re) (U ∘ along z v) (direction a b U V v ∘ along z v) := by
  obtain ⟨A,hA,ha⟩ := (h.drift_good hs hu.good hh).bounded
  obtain ⟨D,hD,hd⟩ := hu.var.bounded
  obtain ⟨M,hM,hm⟩ := hu.good.bounded
  let C := ‖v‖*A+2*‖v‖*D
  have hm' (r) (hr : r ∈ Icc x z.re) := hs.stays hz hv hr
  intro i d
  refine ⟨⟨max M C,le_max_of_le_left hM,fun r hr n => ?_⟩,fun n r hr => ?_⟩
  · have hp := hm' _ hr
    exact ⟨((hm _ hp).mono (le_max_left ..)) i n d,((direction_bound h.valid
      (ha _ hp) (hd _ hp) v).mono (le_max_right ..)) i n d⟩
  exact (hu.deriv _ (hm' _ hr) i n d).comp_hasDerivWithinAt _
    (along_deriv z v r).hasDerivWithinAt (fun _ => hm' _)

end Tracks
end DelayedHopf
