module

public import HopfSolutions.Proof.EvenIntIntegrate

/-! Primitive equation of any continuous Volterra solution, without differentiation at zero. -/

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

def Pointwise (w h k : ℂ) (D E U V : Spectrum) :=
  ∀ x ∈ Interior, ∀ n : ℤ, Even n →
    (w*x-symbol n)*U x n = w*drive h k D E U V x n

lemma integrate (hd : ContinuousOn D Span) (he : ContinuousOn E Span)
    (hu : ContinuousOn U Below) (hv : ContinuousOn V Below)
    (hs : Pointwise w h k D E U V) : Equation w h k D E (prim U) (prim V) := by
  intro x hx n hn
  have hx' := Ioo_subset_Ico_self hx
  have hc : ContinuousOn (fun t => U t n) Below := (Arc.atMode n).continuous.comp_continuousOn hu
  have hi : IntervalIntegrable (fun t : ℝ => w*((t:ℂ)*U t n)) volume 0 x :=
    below_int (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul hc)) hx'
  have hj : IntervalIntegrable (fun t => symbol n * U t n) volume 0 x :=
    (below_int hc hx').const_mul _
  have ht : (∫ t in (0:ℝ)..x, w*((t:ℂ)*U t n)-symbol n*U t n) =
      ∫ t in (0:ℝ)..x, w*drive h k D E U V t n := by
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_le hx.1.le]
    intro t ht
    simpa only [sub_mul,mul_assoc] using hs t ⟨ht.1,ht.2.trans hx.2⟩ n hn
  obtain ⟨h₁,h₂⟩ := driven hd he hu hv hx' h k
  rw [intervalIntegral.integral_sub hi hj,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    time_entry hu hx' n,← prim_at (below_int hu hx'),← prim_at h₁] at ht
  rw [← h₂,Arc.add_apply]
  linear_combination ht

lemma parity (hu : ContinuousOn U Below) (hp : ∀ x ∈ Below, U x n = 0) (hx : x ∈ Below) :
    prim U x n = 0 := by
  rw [prim_at (below_int hu hx)]
  have hh : EqOn (fun t => U t n) (fun _ => 0) (uIcc 0 x) := by
    rw [uIcc_of_le hx.1]
    exact fun _ ht => hp _ (initial_seg hx ht)
  simp [intervalIntegral.integral_congr hh]

end EvenIntegral
end DelayedHopf
