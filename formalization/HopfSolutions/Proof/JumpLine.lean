module

public import HopfSolutions.Proof.JumpRescale

/-! Exact scalar inversion and the change of scale in a vertical increment. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Jump

open Bromwich Emission EvenIntegral

variable {a : Data} {b : Setup} {Y : Inner} {γ x y t v u r B C M : ℝ} {z c w h k : ℂ}

def entry (a : Data) (Y : Inner) (γ x v : ℝ) :=
  liftExp (divided Y.H (Y.input a .direct)) x (vertical γ v) 0

lemma entry_int (m : Model a b Y B) (hg : b.Kstar < γ) (x : ℝ) :
    Integrable (entry a Y γ x) :=
  (Arc.atMode 0).integrable_comp (m.admH.lift_int hg x)

lemma value_eq (m : Model a b Y B) (hg : b.Kstar < γ) (x : ℝ) :
    value a b Y x = (↑(2*π:ℝ):ℂ)⁻¹ * ∫ v, entry a Y γ x v := by
  rw [value,direct,integralField,m.admH.recover_eq hg,inverse,← Complex.coe_smul,Arc.smul_apply,
    Complex.ofReal_inv]
  exact congrArg (_ * ·) (Arc.eval_int (m.admH.lift_int hg x) 0)

lemma entry_sub (a : Data) (Y : Inner) (γ v r : ℝ) :
    entry a Y γ 1 v - entry a Y γ (1-r) v =
      Complex.exp (vertical γ v)*(1-Complex.exp (-(r*vertical γ v)))*
        ((vertical γ v)⁻¹*slowMode a Y (vertical γ v)) := by
  simp only [entry,liftExp,divided,Arc.smul_apply,Arc.sub_apply,pureMode_apply,
    ite_true,Complex.ofReal_one,Complex.ofReal_sub,mul_one,slowMode]
  rw [show vertical γ v*(1-(r:ℂ)) = vertical γ v + -(r*vertical γ v) by ring,
    Complex.exp_add]
  ring

lemma power (hr : 0 < r) (hz : z ≠ 0) :
    ((r:ℂ)*z)^(5/3:ℂ) = (r:ℂ)*(↑(r^(2/3:ℝ)):ℂ)*z*z^(2/3:ℂ) := by
  rw [power_mul hr hz,show (5/3:ℂ) = 1+2/3 by norm_num,Complex.cpow_add _ _
    (Complex.ofReal_ne_zero.mpr hr.ne'),Complex.cpow_add _ _ hz,
    Complex.cpow_one,Complex.cpow_one,Complex.ofReal_cpow hr.le]
  push_cast
  ring

lemma scaled_eq (a : Data) (Y : Inner) (hg : 0 < γ) (hr : 0 < r) (v : ℝ) :
    scaled a Y γ r v =
      (entry a Y γ 1 (v/r) - entry a Y γ (1-r) (v/r)) /
        ((r:ℂ)*(↑(r^(2/3:ℝ)):ℂ)) := by
  have hz : vertical γ (v/r) ≠ 0 := right_ne (by rwa [vert_re] : 0 < (vertical γ (v/r)).re)
  have hp : (vertical γ (v/r))^(2/3:ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hz)
  have h₁ := Complex.ofReal_ne_zero.mpr hr.ne'
  have h₂ := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hr (2/3:ℝ)).ne'
  have he : vertical (r*γ) v = r*vertical γ (v/r) := by
    unfold vertical
    push_cast
    field_simp
  rw [scaled,entry_sub,he,diffKernel,power hr hz,amplitude,Emission.gauge]
  field_simp

end Jump
end DelayedHopf
