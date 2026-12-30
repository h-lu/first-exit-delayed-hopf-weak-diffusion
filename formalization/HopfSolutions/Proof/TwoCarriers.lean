module

public import HopfSolutions.Proof.BandLeak

/-! Exact Fourier identity for a full modulated pair. No projection or aliasing is used in this identity. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Late


open DiskFlow Wiener
variable {a : Data} {η : ℝ} {t : ℂ}

def modulation (n : ℤ) (u : Profile) := (fourier n : Profile)*u

lemma project (n j : ℤ) (u : Profile) :
    coeff j (modulation n u) = coeff (j-n) u := by
  rw [coeff_apply,coeff_apply,fourierCoeff,fourierCoeff]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  change fourier (-j) X * (fourier n X * u X) = fourier (-(j-n)) X * u X
  rw [← mul_assoc,← fourier_add,show -j+n= -(j-n) by omega]

lemma mod_mul (n k : ℤ) (u v : Profile) :
    modulation n u * modulation k v = modulation (n+k) (u*v) := by
  ext1 X
  simp only [modulation,ContinuousMap.mul_apply,fourier_add]
  ring

lemma mod_star (n : ℤ) (u : Profile) :
    star (modulation n u) = modulation (-n) (star u) := by
  ext1 X
  simp only [modulation,ContinuousMap.star_apply,ContinuousMap.mul_apply,
    star_mul,fourier_neg,starRingEnd_apply,mul_comm]

def shift (a : Data) (η : ℝ) (i : Side) := i.sign*N a η
def duplex (a : Data) (η : ℝ) (U : Pair) (t : ℂ) :=
  modulation (shift a η .plus) (U .plus t) + modulation (shift a η .minus) (U .minus t)
def pure (a : Data) (η : ℝ) (U : Pair) : Trace := fun t => fourierCoeff (duplex a η U t)

lemma duplex_eq (a : Data) (η : ℝ) (U : Pair) (i : Side) (t : ℂ) :
    duplex a η U t =
      modulation (shift a η i) (U i t) + modulation (shift a η i.other) (U i.other t) := by
  cases i <;> simp [duplex,Side.other,add_comm]

lemma pure_eq (a : Data) (η : ℝ) (U : Pair) (i : Side) (t : ℂ) (j : ℤ) :
    pure a η U t j = mode U i t (j-shift a η i) +
      mode U i.other t (j-shift a η i.other) := by
  rw [pure,duplex_eq a η U i,← coeff_apply,map_add,project,project]
  rfl

def thirdTerm (U : Pair) (i : Side) (t : ℂ) := tri U i i.other i t

lemma shift_other (a : Data) (η : ℝ) (i : Side) : shift a η i.other = -shift a η i := by
  cases i <;> simp [shift,Side.other,Side.sign]

lemma expand (a : Data) (η : ℝ) (U : Pair) (i : Side) (t : ℂ) :
    duplex a η U t * star (duplex a η U (conj t)) * duplex a η U t =
      modulation (shift a η i) (fundamental U i t) +
      modulation (-shift a η i) (fundamental U i.other t) +
      modulation (3*shift a η i) (thirdTerm U i t) +
      modulation (-(3*shift a η i)) (thirdTerm U i.other t) := by
  have h1 : i.other.other = i := by cases i <;> rfl
  simp only [duplex_eq a η U i,shift_other,star_add,mod_star,neg_neg,add_mul,mul_add,mod_mul]
  generalize shift a η i = n
  simp only [fundamental,thirdTerm,tri,h1,show ∀ u v, modulation n (u+v) =
    modulation n u + modulation n v from fun u v => mul_add _ u v,
    show ∀ u v, modulation (-n) (u+v) = modulation (-n) u + modulation (-n) v
      from fun u v => mul_add _ u v]
  rw [show n+n+n=3*n by ring,show -n+ -n+ -n = -(3*n) by ring]
  simp only [add_neg_cancel,neg_add_cancel,zero_add,add_assoc,add_zero]
  have rearrange (a b c d e f g h : Profile) :
      a+(b+(c+(d+(e+(f+(g+h))))) ) = a+(g+(d+(h+(b+(e+(c+f)))))) := by ac_rfl
  exact rearrange _ _ _ _ _ _ _ _


lemma coeff_pair {f g : Profile} (hi : Summable (fourierCoeff f))
    (hc : Summable (fourierCoeff g)) :
    fourierCoeff (f*g*f) = conv (conv (fourierCoeff f) (fourierCoeff g)) (fourierCoeff f) := by
  have hm := Wiener.coeff_mul (u := f) (v := g) hi hc
  have hj : Summable (fourierCoeff (f*g)) := by rw [hm]; exact conv_summable hi hc
  exact (Wiener.coeff_mul (u := f*g) (v := f) hj hi).trans
    (congrArg (fun p => conv p (fourierCoeff f)) hm)

lemma coeff_reaction {u : Trace} {f g : Profile}
    (hf : fourierCoeff f = u t) (hg : fourierCoeff g = u (conj t))
    (hs : Summable (u t)) (hs' : Summable (u (conj t))) :
    Cells.react u t = fourierCoeff (f * star g * f) := by
  have hh : fourierCoeff (star g) = fun j => conj (u (conj t) (-j)) := by
    funext j
    rw [coeff_star,hg]
  have hc : Summable (fourierCoeff (star g)) := by
    rw [hh]
    apply Summable.of_norm
    simpa [Function.comp_def] using! hs'.norm.comp_injective (Equiv.neg ℤ).injective
  have hi : Summable (fourierCoeff f) := by rwa [hf]
  exact (congrArg₂ conv (congrArg₂ conv hf.symm hh.symm) hf.symm).trans
    (coeff_pair (f := f) (g := star g) hi hc).symm


lemma pure_cubic (a : Data) (η : ℝ) (U : Pair) (i : Side) (t : ℂ)
    (hs : Summable (pure a η U t)) (hs' : Summable (pure a η U (conj t))) (j : ℤ) :
    Cells.react (pure a η U) t j =
      coeff (j-shift a η i) (fundamental U i t) +
      coeff (j- -shift a η i) (fundamental U i.other t) +
      coeff (j-3*shift a η i) (thirdTerm U i t) +
      coeff (j- -(3*shift a η i)) (thirdTerm U i.other t) := by
  have he := coeff_reaction (u := pure a η U) (f := duplex a η U t)
    (g := duplex a η U (conj t)) rfl rfl hs hs'
  rw [he,expand a η U i,← coeff_apply,map_add,map_add,map_add,project,project,project,project]

end Late
end DelayedHopf
