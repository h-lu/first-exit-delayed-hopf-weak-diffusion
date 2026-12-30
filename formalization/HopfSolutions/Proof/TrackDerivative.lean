module

public import HopfSolutions.Proof.TrackLimit

/-! Directional derivatives at every characteristic point, including the two ends. -/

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

lemma integral_deriv {F : ℝ → ℂ} (hf : ContinuousOn F (Icc x y)) (hs : s ∈ Icc x y) :
    HasDerivWithinAt (fun u => ∫ r in x..u, F r) (F s) (Icc x y) s := by
  have h := hs.1.trans hs.2
  let G := fun r => F (projIcc _ _ h r)
  have hc : Continuous G := hf.domRestrict.comp continuous_projIcc
  have he {t} (ht : t ∈ Icc x y) : G t = F t := by simp [G,projIcc_of_mem h ht]
  have hi (u) (hu : u ∈ Icc x y) : (∫ r in x..u, F r) = ∫ r in x..u, G r := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hu.1]
    exact fun r hr => (he ⟨hr.1,hr.2.trans hu.2⟩).symm
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable x s)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  rw [he hs] at hd
  exact hd.hasDerivWithinAt.congr hi (hi _ hs)

lemma on_ray (hv : Slope a v) (hz : z ∈ triangle a x y) (hf : ContinuousOn f (triangle a x y)) :
    ContinuousOn (fun r => f (along z v r)) (Icc x z.re) :=
  hf.comp (by unfold along; fun_prop) (fun _ => hv.back hz)

lemma along_out (hv : Slope a v) (x s : ℝ) (q z : ℂ) (f g : ℂ → ℂ) :
    out x v q g f (along z v s) = Complex.exp (-q*s) *
      (Complex.exp (q*x)*g (along z v x) +
        ∫ r in x..s, Complex.exp (q*r)*f (along z v r)) := by
  simp only [out,drive,loadTerm,kernel,hv.re,hv.along_along,Complex.ofReal_sub,
    mul_add]
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  · rw [← mul_assoc,← Complex.exp_add]
    ring_nf
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  rw [← mul_assoc,← Complex.exp_add]
  ring_nf

lemma deriv_out (hv : Slope a v) (hz : z ∈ triangle a x y) (hf : ContinuousOn f (triangle a x y))
    (q : ℂ) (g : ℂ → ℂ) (hs : s ∈ Icc x z.re) :
    HasDerivWithinAt (fun r => out x v q g f (along z v r))
      (-q*out x v q g f (along z v s) + f (along z v s)) (Icc x z.re) s := by
  have hc : ContinuousOn (fun r : ℝ => Complex.exp (q*r)*f (along z v r)) (Icc x z.re) :=
    ContinuousOn.mul (by fun_prop) (on_ray hv hz hf)
  have hd := ((((hasDerivAt_id' s).ofReal_comp.const_mul (-q)).cexp).hasDerivWithinAt).mul
    ((integral_deriv hc hs).const_add (Complex.exp (q*x)*g (along z v x)))
  simp_rw [along_out hv]
  convert hd using 1
  simp only [Complex.ofReal_one,mul_one]
  rw [← mul_assoc (Complex.exp _) (Complex.exp _),← Complex.exp_add,neg_mul q (s:ℂ),neg_add_cancel,
    Complex.exp_zero]
  ring

def Problem.rhsTotal (P : Problem) (z : ℂ) (u : Jet) : Jet :=
  fun i n d => -P.q i n * u i n d + P.rhs z u i n d

lemma Problem.Solves.entry (hu : P.Solves a x y U) (hz : z ∈ wall a x y) :
    U z = P.init z := by
  rw [hu.2 hz.1]
  funext i n d
  simp [Problem.step,out,drive,kernel,hz.2.symm]

lemma Problem.Solves.direction (hu : P.Solves a x y U) (ha : a.Valid)
    (hc : ContinuousOn (fun z => P.rhs z (U z) i n d) (triangle a x y))
    (hz : z ∈ triangle a x y) (hs : s ∈ Icc x z.re) :
    let w := along z (velocity a i n)
    HasDerivWithinAt (fun r => U (w r) i n d)
      (P.rhsTotal (w s) (U (w s)) i n d) (Icc x z.re) s := by
  have hv := velocity_slope ha i n
  have he (r) (hr : r ∈ Icc x z.re) :=
    congrFun (congrFun (congrFun (hu.2 (hv.back hz hr)) i) n) d
  dsimp only [Problem.rhsTotal]
  rw [he s hs]
  exact (deriv_out hv hz hc (P.q i n) (fun z => P.init z i n d) hs).congr he (he s hs)

end Tracks
end DelayedHopf
