module

public import HopfSolutions.Proof.EvenIntEquation

/-! Comparison of the actual inverse with the primitive of the normalized even solution. -/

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

lemma tilt_below (hu : ContinuousOn U Below) (c : ℂ) : ContinuousOn (tilt c U) Below :=
  (show ContinuousOn (fun x : ℝ => Complex.exp (c*x)) Below by clear hu; fun_prop).smul hu

lemma tilt_vol (c : ℂ) (D U : Spectrum) (x : ℝ) :
    convTime (tilt c D) (tilt c U) x = Complex.exp (c*x) • convTime D U x := by
  rw [convTime,convTime,← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro v _
  simp only [tilt,map_smul,_root_.smul_apply,smul_smul,← Complex.exp_add,
    Complex.ofReal_sub,mul_sub,add_sub_cancel]

lemma tilt_drive (c h k : ℂ) (D E U V : Spectrum) (x : ℝ) :
    drive h k (tilt c D) (tilt c E) (tilt c U) (tilt c V) x =
      Complex.exp (c*x) • drive h k D E U V x := by
  rw [drive,drive,tilt_vol,tilt_vol,tilt,tilt,smul_add,smul_add,smul_add,smul_comm h,
    smul_comm k]

lemma shifted_eq (s : Pointwise w h k D E U V) (c : ℂ) :
    Pointwise w h k (tilt c D) (tilt c E) (tilt c U) (tilt c V) := by
  intro x hx n hn
  rw [tilt_drive,tilt,Arc.smul_apply,Arc.smul_apply,mul_left_comm (w*x-symbol n),
    s x hx n hn,mul_left_comm]

lemma shifted (hw : w ∈ Arc.zone) (s : EvenFlow.System w h k U V) (c : ℂ) :
    System w h k (tilt c (common w)) (tilt c (cross w .plus)) (tilt c (cross w .minus))
      (prim (tilt c U)) (prim (tilt c V)) := by
  have hu := tilt_below s.u c
  have hv := tilt_below s.v c
  have hd := tilt_cont (physicalK_cont hw .plus .minus) c
  have hs : Pointwise 1 h k (common w) (cross w .plus) U V := by
    intro x hx n hn
    rw [one_mul,one_mul]
    exact s.plus x hx n hn
  have ht : Pointwise w k h (common w) (cross w .minus) V U := s.minus
  refine ⟨prim_below hu,prim_below hv,?_,
    integrate hd (tilt_cont (cross_cont hw .plus) c) hu hv (shifted_eq hs c),
    integrate hd (tilt_cont (cross_cont hw .minus) c) hv hu (shifted_eq ht c)⟩
  intro x hx n hn
  exact ⟨parity hu (fun t ht => by rw [tilt,Arc.smul_apply,(s.parity t ht n hn).1,mul_zero]) hx,
    parity hv (fun t ht => by rw [tilt,Arc.smul_apply,(s.parity t ht n hn).2,mul_zero]) hx⟩

lemma comparison (m : Model a b Y B) (hc : Shifted a b Y c)
    (ho : OddSystem (arc a.p) P Q)
    (he : EvenSystem (arc a.p) (Y.input a .direct) (Y.input a .reflected) P Q U V)
    (hx : x ∈ Interior) :
    direct a b Y x = prim (tilt c U) x ∧ reflected a b Y x = prim (tilt c V) x := by
  have hw := Arc.arc_zone m.p
  have hn := Arc.arc_norm a.p
  have hs := (system_iff hw (kernels hw hn ho)).mp he
  exact (measured m hc).unique (shifted hw hs c) hn
    (tilt_cont (physicalK_cont hw .plus .minus) c) (tilt_cont (cross_cont hw .plus) c)
    (tilt_cont (cross_cont hw .minus) c) hx

end EvenIntegral
end DelayedHopf
