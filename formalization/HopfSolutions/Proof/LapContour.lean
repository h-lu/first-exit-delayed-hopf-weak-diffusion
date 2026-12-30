module

public import HopfSolutions.Proof.LapHorizontal

/-! Cauchy deformation on finite rectangles and equality of the inverse transforms. -/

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
variable {z w c h : ℂ} {n : ℤ} {F : ℂ → E} {f : ℝ → E} {A : ℂ → Modes} {P Q : Spectrum}

lemma Admissible.rectangle (hF : Admissible k B F) (ha : k < α) (hg : k < γ)
    (x v : ℝ) :
    horizontal F α γ x (-v) - horizontal F α γ x v +
      Complex.I • (∫ y in -v..v, liftExp F x (vertical γ y)) -
      Complex.I • (∫ y in -v..v, liftExp F x (vertical α y)) = 0 := by
  have he := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (liftExp F x)
    (vertical α (-v)) (vertical γ v)
  simp only [vert_re,vert_im] at he
  have hh : DifferentiableOn ℂ (liftExp F x)
      (Set.uIcc α γ ×ℂ Set.uIcc (-v) v) := by
    intro z hz
    have hz' : z.re ∈ Set.uIcc α γ := hz.1
    have hd := hF.hol _ (lt_of_lt_of_le (lt_min ha hg) hz'.1)
    exact ((show DifferentiableAt ℂ (fun w : ℂ => Complex.exp (w*x)) z by fun_prop).smul
      hd).differentiableWithinAt
  simpa only [horizontal,vertical,mul_comm _ Complex.I] using he hh

lemma Admissible.shift (hF : Admissible k B F) (ha : k < α) (hg : k < γ) (x : ℝ) :
    inverse F α x = inverse F γ x := by
  have ht : Tendsto (fun v : ℝ => |v|) atTop atTop := tendsto_atTop_mono le_abs_self tendsto_id
  have hs : Tendsto (fun v : ℝ => |-v|) atTop atTop := by simpa using ht
  have h₁ := hF.horizontal_limit (u := fun v => -v) ha hg hs x
  have h₂ := hF.horizontal_limit (u := fun v => v) ha hg ht x
  have hh {γ} (hg : k < γ) := (intervalIntegral_tendsto_integral (hF.lift_int hg x)
    tendsto_neg_atTop_atBot tendsto_id).const_smul Complex.I
  have hz := ((h₁.sub h₂).add (hh hg)).sub (hh ha)
  have he := tendsto_nhds_unique (hz.congr' (Eventually.of_forall (hF.rectangle ha hg x)))
    tendsto_const_nhds
  rw [sub_zero,zero_add,sub_eq_zero] at he
  rw [inverse,inverse,smul_right_injective _ Complex.I_ne_zero he]

end Bromwich
end DelayedHopf
