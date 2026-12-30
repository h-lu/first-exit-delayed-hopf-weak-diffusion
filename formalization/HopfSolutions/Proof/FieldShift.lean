module

public import HopfSolutions.Proof.FieldFlow

/-! Differentiation of the comparison vector, including the diagonal correction. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Field

open Branch Taylor Carrier

variable {a : Data} {η χ χ₀ r R K B C H θ δ ε R₀ : ℝ} {t z w e : ℂ}
variable {i : Channel} {j : Side} {Y X : Space} {A : Waves} {W : Space → Factors}
variable {u v h b D : Quad} {y : ℝ} {f g : ℝ → ℂ} {n m : ℕ}

lemma gap_D (a : Data) (η χ : ℝ) (X : Space) (t : ℂ) :
    HasDerivAt (shiftedGap a η χ X) (-1) t :=
  (hasDerivAt_id' t).const_sub _

lemma shift_D (ht : shiftedGap a η χ X t ∈ Complex.slitPlane) :
    HasDerivAt (shiftedArg a η χ X)
      (1 + (η:ℂ)/shiftedGap a η χ X t * gammaShift a χ) t := by
  have hd := (gap_D a η χ X t).clog ht
  have hn := Complex.slitPlane_ne_zero ht
  have he : HasDerivAt (fun w => w+(η:ℂ)*gammaShift a χ*(-Complex.log (shiftedGap a η χ X w)))
      (1+(η:ℂ)/shiftedGap a η χ X t * gammaShift a χ) t := by
    convert (hasDerivAt_id' t).add (hd.neg.const_mul (η*gammaShift a χ:ℂ)) using 1
    field_simp
  apply he.congr_of_eventuallyEq
  filter_upwards [(gap_D a η χ X t).continuousAt.eventually
    (Complex.isOpen_slitPlane.mem_nhds ht)] with w hw
  rw [shiftedArg,one_div,Complex.log_inv _ (Complex.slitPlane_arg_ne_pi hw)]

lemma leading_D (ht : shiftedGap a η χ X t ∈ Complex.slitPlane) (i : Channel) (j : Side) :
    let d := shiftedGap a η χ X t
    HasDerivAt (fun w => diagonal a η χ X (shiftedGap a η χ X w) i j)
      (diagonal a η χ X d i j*(i.coeff (beta χ)/2)/d) t := by
  let d := shiftedGap a η χ X
  let b := match i with | .direct => a.p*π/2 | .reflected => -(a.p*π/2)
  let k := Complex.I * Real.exp b * i.coeff (polar a η χ X j)
  have hn := Complex.slitPlane_ne_zero ht
  have hd := (((((gap_D a η χ X t).clog ht).const_add (Real.log 6:ℂ)).mul_const
    (-i.coeff (beta χ)/2)).cexp).const_mul k
  dsimp only
  refine HasDerivAt.congr_of_eventuallyEq (f := fun w => k *
    Complex.exp ((Real.log 6 + Complex.log (d w))*(-i.coeff (beta χ)/2))) ?_ ?_
  swap
  · filter_upwards [(gap_D a η χ X t).continuousAt.eventually
      (Complex.isOpen_slitPlane.mem_nhds ht)] with w hw
    exact congrArg (k * ·) (pow_expand (Complex.slitPlane_ne_zero hw) χ i)
  change HasDerivAt _ (k*powFactor χ i (d t)*(i.coeff (beta χ)/2)/(d t)) _
  rw [pow_expand (show d t ≠ 0 from hn)]
  convert hd using 1
  unfold d
  field_simp

def upperD (a : Data) (η χ : ℝ) (W : Space → Factors) (v : Quad)
    (X : Space) (t : ℂ) : Quad :=
  let d := shiftedGap a η χ X t
  let u := extended a W X (shiftedArg a η χ X t)
  fun i j => (1 + (η:ℂ)/d*gammaShift a χ)*F a χ u i j +
    η/d^2 * diagonal a η χ X d i j*(1+i.coeff (beta χ)/2)*v i j

lemma upper_D (ha : a.Valid) (hW : ContinuedFamily a η χ A W)
    (ht : modelDomain a η χ X t .upper) (v : Quad) (i : Channel) (j : Side) :
    HasDerivAt (fun w => upperModel a η χ W v X w i j) (upperD a η χ W v X t i j) t := by
  obtain ⟨_,hs,hb⟩ := ht
  have hn := Complex.slitPlane_ne_zero hs
  have hd := (extended_D ha hW hb i j).comp t (shift_D hs)
  have he := (((hasDerivAt_const t (η:ℂ)).div (gap_D a η χ X t) hn).mul
    (leading_D hs i j)).mul_const (v i j)
  convert hd.add he using 1
  · rfl
  simp only [upperD,Pi.div_apply]
  field_simp
  ring

end Field
end DelayedHopf
