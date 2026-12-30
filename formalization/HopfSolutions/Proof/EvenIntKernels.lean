module

public import HopfSolutions.Proof.EvenIntFields

/-! Identification of all three primitive kernels by the measured translation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace EvenIntegral

open Emission Bromwich EvenFlow

variable {a : Data} {b : Setup} {Y : Inner} {K x t v r B C L : ℝ} {z c w h k : ℂ} {n : ℤ}
variable {P Q R S D E U V : Spectrum} {A G H J : ℂ → Modes}

open Drift

lemma double_tilt {i j : Side} (hw : w ∈ Arc.zone)
    (hp : EqOn P (tilt c (Arc.odd w i)) Span) (hq : EqOn Q (tilt c (Arc.odd w j)) Span)
    (hx : x ∈ Span) : product2 P Q x = (1/2:ℂ) • tilt c (physicalK w i j) x := by
  have ht : Arc.average2 P Q x =
      Arc.average2 (tilt c (Arc.odd w i)) (tilt c (Arc.odd w j)) x := by
    apply integral_congr_ae
    filter_upwards [Arc.arc_mem] with t ht
    have hi := ht
    rw [Arc.pair,Arc.pair,hp (Arc.in_time hx hi),hq (Arc.in_time hx (Arc.reflect_time hi))]
  rw [product2_at _ _ hx.1,ht,tilt_pair,tilt]
  apply Arc.ext
  intro n
  rw [Arc.smul_apply,Arc.smul_apply,Arc.smul_apply,Arc.smul_apply,physicalK_eq hw _ _ hx,
    volKernel,Arc.double_eq (Arc.odd_cont hw i) (Arc.odd_cont hw j) hx]
  ring

lemma twice_common (hw : w ∈ Arc.zone) (hp : EqOn P (tilt c (Arc.odd w .plus)) Span)
    (hq : EqOn Q (tilt c (Arc.odd w .minus)) Span) :
    EqOn (twice P Q) (tilt c (common w)) Span := by
  intro x hx
  rw [twice,double_tilt hw hp hq hx,smul_smul,show (2:ℂ)*(1/2)=1 by norm_num,one_smul]
  rfl

lemma once_cross {i : Side} (hw : w ∈ Arc.zone) (hp : EqOn P (tilt c (Arc.odd w i)) Span) :
    EqOn (product2 P P) (tilt c (cross w i)) Span := by
  intro x hx
  rw [double_tilt hw hp hp hx,tilt,tilt,cross,smul_comm]

lemma measured (m : Model a b Y B) (hc : Shifted a b Y c) :
    System (arc a.p) (Y.input a .direct) (Y.input a .reflected)
      (tilt c (common (arc a.p))) (tilt c (cross (arc a.p) .plus)) (tilt c (cross (arc a.p) .minus))
      (direct a b Y) (reflected a b Y) :=
  (fields m).kernels (twice_common (Arc.arc_zone m.p) hc.1 hc.2)
    (once_cross (Arc.arc_zone m.p) hc.1) (once_cross (Arc.arc_zone m.p) hc.2)

end EvenIntegral
end DelayedHopf
