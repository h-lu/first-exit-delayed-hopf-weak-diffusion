module

public import HopfSolutions.Proof.EvenIntPair

/-! Both primitive equations for the actual limit, with the kernels from the odd inverses. -/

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

def direct (a : Data) (b : Setup) (Y : Inner) :=
  integralField b.Kstar Y.H (Y.input a .direct)
def reflected (a : Data) (b : Setup) (Y : Inner) :=
  integralField b.Kstar Y.K (Y.input a .reflected)

def twice (P Q : Spectrum) (x : ℝ) := (2:ℂ) • product2 P Q x

lemma fields (m : Model a b Y B) :
    let P := oddField b.Kstar Y.A
    let Q := oddField b.Kstar Y.C
    System (arc a.p) (Y.input a .direct) (Y.input a .reflected)
      (twice P Q) (product2 P P) (product2 Q Q) (direct a b Y) (reflected a b Y) := by
  have h := match_integral m.admH
  have k := match_integral m.admK
  have hp := (zero_lt_one.trans m.room).le
  have hd := (match_double m.admA m.admC).scale 2
  refine ⟨h.cont.mono (fun _ hx => hx.1),k.cont.mono (fun _ hx => hx.1),?_,?_,?_⟩
  · intro x hx n hn
    exact ⟨even_parity m.admH (fun z hz => ((m.parity z hz.le n).2 hn).1) hn hx.1,
      even_parity m.admK (fun z hz => ((m.parity z hz.le n).2 hn).2) hn hx.1⟩
  · apply equation hp hd (match_double m.admA m.admA) h k (fun _ hz => m.analytic (by simp) hz)
    intro z hz n
    rw [neg_mul,one_mul,one_mul,map_smul,_root_.smul_apply,Arc.smul_apply,← add_assoc]
    exact (m.system.2 z hz n).2.2.1
  apply equation hp hd (match_double m.admC m.admC) k h (fun _ hz => m.analytic (by simp) hz)
  intro z hz n
  rw [map_smul,_root_.smul_apply,Arc.smul_apply]
  exact (m.system.2 z hz n).2.2.2

lemma prim_congr (he : EqOn P Q Span) (hx : x ∈ Span) : prim P x = prim Q x := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hx.1]
  exact he.mono (Icc_subset_Icc_right hx.2)

lemma vol_congr (he : EqOn P Q Span) (hx : x ∈ Span) (U : Spectrum) :
    convTime P U x = convTime Q U x := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hx.1]
  intro v hv
  simp only [he (sub_mem hx hv)]

lemma source_congr {D' E' : Spectrum} (hd : EqOn D D' Span) (he : EqOn E E' Span)
    (hx : x ∈ Span) : source h k D E U V x = source h k D' E' U V x := by
  rw [source,source,prim_congr hd hx,prim_congr he hx,vol_congr hd hx,vol_congr he hx]

lemma System.kernels {D' P' Q' : Spectrum} (s : System w h k D P Q U V)
    (hd : EqOn D D' Span) (hp : EqOn P P' Span) (hq : EqOn Q Q' Span) :
    System w h k D' P' Q' U V := by
  refine ⟨s.u,s.v,s.parity,?_,?_⟩
  · intro x hx n hn
    rw [← source_congr hd hp (Ioo_subset_Icc_self hx)]
    exact s.plus x hx n hn
  intro x hx n hn
  rw [← source_congr hd hq (Ioo_subset_Icc_self hx)]
  exact s.minus x hx n hn

end EvenIntegral
end DelayedHopf
