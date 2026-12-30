module

public import HopfSolutions.Proof.EvenIntEndpoint

/-! Identification of the endpoint quotient with the translated arc response. -/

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

def value (a : Data) (b : Setup) (Y : Inner) (x : ℝ) := direct a b Y x 0

lemma response (m : Model a b Y B) (hc : Shifted a b Y c)
    (hz : Response (arc a.p) (Y.input a .direct) (Y.input a .reflected) z) :
    Tendsto (increment (value a b Y)) (𝓝[>] 0) (𝓝 (3/2*(Complex.exp c*z))) := by
  obtain ⟨P,Q,U,V,ho,he,hl⟩ := hz
  have hu := tilt_below he.1 c
  have h₀ : ContinuousAt (value a b Y) 1 :=
    ((Arc.atMode 0).continuous.comp m.admH.recover_cont).continuousAt
  have hd (t : ℝ) (ht : t ∈ Interior) :
      HasDerivAt (value a b Y) (Drift.tilt c U t 0) t := by
    have h : HasDerivAt (prim (Drift.tilt c U)) (Drift.tilt c U t) t := below_deriv hu ht
    have hh := ((Arc.atMode 0).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h
    apply hh.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    exact congrArg (fun u : Modes => u 0) (comparison m hc ho he hx).1
  apply endpoint h₀ hd
  have ht : Tendsto (fun t : ℝ => Complex.exp (c*t)) (𝓝[<] 1) (𝓝 (Complex.exp c)) := by
    have hh := (show Continuous (fun t : ℝ => Complex.exp (c*t)) by clear hu; fun_prop).tendsto 1
    simpa using hh.mono_left (nhdsWithin_le_nhds (s := Iio 1))
  exact (ht.mul hl).congr' (Eventually.of_forall fun t => by
    simp only [Drift.tilt,Arc.smul_apply]; exact mul_left_comm ..)

lemma limit_response (m : Model a b Y B) (hc : Shifted a b Y c) (law : ArcLaw) :
    Tendsto (increment (value a b Y)) (𝓝[>] 0) (𝓝 (3/2*(Complex.exp c*
      (Y.input a .direct*ell₁ a.p + Y.input a .reflected*ell₂ a.p)))) :=
  response m hc (((law.1 a.p (Ioo_subset_Icc_self m.valid.p_mem)).2.1 _ _ _).mpr rfl)

end EvenIntegral
end DelayedHopf
