module

public import HopfSolutions.Proof.JumpLine

/-! The precise coefficient identity from the two limits of the same increment. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Jump

open Bromwich Emission EvenIntegral

variable {a : Data} {b : Setup} {Y : Inner} {γ x y t v u r B C M : ℝ} {z c w h k : ℂ}

lemma increment_eq (m : Model a b Y B) (hg : b.Kstar < γ) (hr : 0 < r) :
    increment (value a b Y) r =
      (↑(2*π:ℝ):ℂ)⁻¹ * ∫ v, scaled a Y γ r v := by
  have hp := (zero_lt_one.trans m.room).trans hg
  have he : scaled a Y γ r = fun v =>
      (entry a Y γ 1 (v/r) - entry a Y γ (1-r) (v/r)) /
        ((r:ℂ)*(↑(r^(2/3:ℝ)):ℂ)) := funext (scaled_eq a Y hp hr)
  rw [increment,value_eq m hg,value_eq m hg,he,integral_div,
    integral_sub ((entry_int m hg _).comp_div hr.ne') ((entry_int m hg _).comp_div hr.ne'),
    Measure.integral_comp_div,Measure.integral_comp_div,abs_of_pos hr,
    Complex.real_smul,Complex.real_smul]
  have h₁ := Complex.ofReal_ne_zero.mpr hr.ne'
  have h₂ := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hr (2/3:ℝ)).ne'
  field_simp

lemma limit_vertical (m : Model a b Y B) (ho : Outgoing a b Y c) :
    Tendsto (increment (value a b Y)) (𝓝[>] 0)
      (𝓝 ((↑(2*π:ℝ):ℂ)⁻¹ * (-Complex.I*(3/2)*Complex.Gamma (1/3)*c))) := by
  obtain ⟨γ,hg⟩ := exists_gt b.Kstar
  exact ((scale_integral m hg ho).const_mul _).congr'
    (Drift.small.mono fun _ hr => (increment_eq m hg hr.1).symm)

theorem identity (m : Model a b Y B) (ho : Outgoing a b Y z)
    (hc : Shifted a b Y c) (law : ArcLaw) :
    Complex.exp c * (Y.input a .direct*ell₁ a.p + Y.input a .reflected*ell₂ a.p) =
      -Complex.I * Complex.Gamma (1/3) / (2*π) * z := by
  have he := tendsto_nhds_unique (limit_response m hc law) (limit_vertical m ho)
  push_cast at he
  linear_combination 2/3 * he

end Jump
end DelayedHopf
