module

public import HopfSolutions.Proof.LapSlice

/-! Cubic products and their inverse transforms in the full Wiener space. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Bromwich

open Emission

variable {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [NormedAddCommGroup G] [NormedSpace ℂ G]
variable [NormedAddCommGroup H] [NormedSpace ℂ H]
variable {a : Data} {b : Setup} {Y : Inner} {k x y t r s u v α γ δ ε B C K D M L : ℝ}
variable {z w c : ℂ} {n : ℤ} {F : ℂ → E} {f : ℝ → E} {A : ℂ → Modes} {P Q : Spectrum}

variable {R : Spectrum} {A' A'' : ℂ → Modes}

lemma triple_integral (hp : Continuous P) (hq : Continuous Q) (hr : Continuous R)
    (hx : 0 < x) :
    (∫ u in (0:ℝ)..x, Arc.mul (rawOdd P u) (product2 Q R (x-u))) =
      product3 P Q R x := by
  have hc : ContinuousOn (Arc.tri P Q R x) Arc.triangle := by
    unfold Arc.tri Arc.part
    exact ((Arc.mul.continuous.comp ((Arc.mul.continuous.comp
      (hp.comp (by fun_prop))).clm_apply (hq.comp (by fun_prop)))).clm_apply
        (hr.comp (by fun_prop))).continuousOn
  erw [rescale_unit hx]
  rw [product3,Arc.average3,Arc.dir_eq hc,← intervalIntegral.integral_smul]
  erw [Arc.integral_unit,Arc.integral_unit]
  apply integral_congr_ae
  filter_upwards [Arc.unit_mem] with t ht
  exact triple_slice P hq hr hx ht

lemma triple_pair (hp : Pair k (rawOdd P) A) (hq : Pair k (rawOdd Q) A')
    (hr : Pair k (rawOdd R) A'') (hP : Continuous P) (hQ : Continuous Q)
    (hR : Continuous R) :
    Pair k (product3 P Q R) (fun z => Arc.mul (Arc.mul (A z) (A' z)) (A'' z)) := by
  have he := double_pair hq hr hQ hR
  have hn : ∀ ⦃x⦄, x < 0 → product3 P Q R x = 0 := by
    intro x hx
    have hh : rootK x = 0 := Real.sqrt_eq_zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hx.le)
    simp [product3,hh]
  refine (hp.product he Arc.mul hn (product3_cont hP hQ hR)
    (fun x hx => (hp.conv_interval he _ hx.le).trans (triple_integral hP hQ hR hx))).congr ?_
  exact fun _ _ => (Arc.mul_assoc' ..).symm

end Bromwich
end DelayedHopf
