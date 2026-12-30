module

public import HopfSolutions.Proof.TrackDifferential

/-! First derivatives of the true local transport and its vertical variation on any unmodified slab. -/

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

lemma Law.direction (h : Law a x b S U G R) (ha : a.Valid)
    (hs : Back a x y S) (hz : z ∈ S) (hr : r ∈ Icc x z.re) (i n d) :
    let w := along z (velocity a i n)
    HasDerivWithinAt (fun s => U (w s) i n d)
      (-b.heat i n*U (w r) i n d + R (w r) i n d) (Icc x z.re) r := by
  have hv := velocity_slope ha i n
  have he (s) (ht : s ∈ Icc x z.re) := h.eq _ (hs.stays hz hv ht) i n d
  have hd := (h.cont i n d).comp (show ContinuousOn (along z (velocity a i n)) (Icc x z.re)
    by unfold along; fun_prop) (fun s ht => hs.stays hz hv ht)
  have hh := integral_deriv
    (show ContinuousOn (fun s : ℝ => Complex.exp (b.heat i n*s)*R (along z (velocity a i n) s) i n d)
      (Icc x z.re) from ContinuousOn.mul (by fun_prop) hd) hr
  let v := velocity a i n
  let q := b.heat i n
  have hq := ((((hasDerivAt_id' r).ofReal_comp.const_mul (-q)).cexp).hasDerivWithinAt).mul
    (hh.const_add (Complex.exp (q*x)*G (along z v x) i n d))
  simp_rw [along_out hv] at he
  dsimp only
  rw [he r hr]
  refine HasDerivWithinAt.congr (f := fun s : ℝ => Complex.exp (-q*s) *
    (Complex.exp (q*x)*G (along z v x) i n d + ∫ l in x..s,
      Complex.exp (q*l)*R (along z v l) i n d)) ?_ he (he r hr)
  convert hq using 1
  dsimp only [v,q,Complex.ofReal_one,mul_one]
  rw [← mul_assoc (Complex.exp _) (Complex.exp _),← Complex.exp_add,neg_mul (b.heat i n) (r:ℂ),
    neg_add_cancel,Complex.exp_zero]
  ring

def drift (b : Coeff) (z : ℂ) (u : Jet) : Jet :=
  fun i n d => -b.heat i n * u i n d + b.load z u i n d

def grad (a : Data) (b : Coeff) (U V : ℂ → Jet) (z : ℂ) (i : Channel) (n : ℤ) (d : ℕ) :=
  differential (velocity a i n) (drift b z (U z) i n d) (V z i n d)

structure Regular (a : Data) (x : ℝ) (b : Coeff) (S : Set ℂ) (U V : ℂ → Jet) : Prop where
  good : Good S U
  var : Good S V
  deriv : ∀ z ∈ S, ∀ i n d, HasFDerivWithinAt (fun w => U w i n d) (grad a b U V z i n d) S z
  vert : ∀ z ∈ S, ∀ r ∈ Icc x z.re, ∀ i n d, let w := along z (velocity a i n)
    HasDerivWithinAt (fun s => V (w s) i n d) (-b.heat i n * V (w r) i n d +
      variations b U V (w r) i n d) (Icc x z.re) r

lemma drift_cont (b : Coeff) (hu : Good S U) (i n d) :
    ContinuousOn (fun z => drift b z (U z) i n d) S :=
  (continuousOn_const.mul (hu.cont i n d)).add (b.load_cont hu i n d)

lemma regular (hs : Back a x y S) (h : Size a x y b c K) (hg : Vertical (wall a x y) G H A)
    (hc : Good S U) (hc' : Good S V) (hu : Law a x b S U G (forcing b U))
    (hv : Law a x b S V H (variations b U V)) :
    Regular a x b S U V := by
  obtain ⟨D,hD⟩ := vertical hs h hg hc hc' hu hv
  refine ⟨hc,hc',fun z hz i n d => ?_,fun _ hz _ hr => hv.direction h.valid hs hz hr⟩
  have hh : Sides x (velocity a i n) S (fun w => U w i n d)
      (fun w => drift b w (U w) i n d) (fun w => V w i n d) (D*sqTail n) := by
    refine ⟨mul_nonneg hD.pos (sqTail_pos n).le,drift_cont b hc i n d,hc'.cont i n d,
      fun _ hw _ hr => hu.direction h.valid hs hw hr i n d,?_⟩
    intro δ w hw
    exact (hD.quad δ w hw i n d).trans_eq (by ring)
  exact hh.derivative hs h.valid (velocity_slope h.valid ..) hz

theorem on_slab (h : Size a x y b c K) (hg : Vertical (wall a x y) G H A)
    (hc : Good (triangle a x y) U) (hu : Exact a x y t b G U)
    (hv : (b.varied H U).Solves a x y V) :
    Regular a x b (slab a x y t) U V := by
  apply regular (slab_back ..) h hg (hc.mono (slab_sub ..)) (hv.1.mono (slab_sub ..))
  · refine ⟨b.load_cont (hc.mono (slab_sub ..)),fun z hz i n d => ?_⟩
    exact congrFun (congrFun (congrFun (hu hz) i) n) d
  refine ⟨fun i n d => ((b.variation_cont hc hv.1 i n d).add
    (continuousOn_const.mul (b.time_cont hc i n d))).mono (slab_sub ..),fun z hz i n d => ?_⟩
  exact congrFun (congrFun (congrFun (hv.2 hz.1) i) n) d

end Tracks
end DelayedHopf
