module

public import HopfSolutions.Proof.StabilityCore

/-! Uniform lower bounds for both weights at the terminal time. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Stability

open DampingEnergy LocalPDE Persist Picard
variable {a : Data} {η χ s t r R x y z v δ ε A B C D H K M P c q b m j T : ℝ}
variable {u : Trajectory} {X : Space}
variable {w w' V V' g h e k Z W ξ ζ ω β : ℂ}
variable {U U' Y Y' F F' G G' : ℝ → ℝ → ℂ} {f g₀ h₀ : ℝ → ℂ}

lemma inside_front (he : 0 < η) (hz : |z| ≤ core η) (c T) :
    insideMin ≤ front η c T T z := by
  have hx : |z/(η^2)| ≤ 3 := by
    rw [abs_div,abs_of_pos (sq_pos_of_pos he),div_le_iff₀ (sq_pos_of_pos he)]
    exact hz
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  have hp : 0 < 1+side η c T T z+side η c T T (-z) :=
    add_pos (add_pos zero_lt_one (side_pos ..)) (side_pos ..)
  apply inv_anti₀ hp
  simp only [side,sub_self,mul_zero,sub_zero,neg_div]
  linarith only [Real.exp_le_exp.mpr h₂,Real.exp_le_exp.mpr
    (show -(z/(η^2)) ≤ 3 by linarith only [h₁])]

lemma inside_static (he : η ∈ Ioc 0 1) (hε : decay (span η) (Picard.reach η) ≤ minimum)
    (hz : |z| ≤ core η) : minimum ≤ (ψ η z) := by
  have hd := span_pos he.1
  have h₀ : (η^2) ≤ span η := by
    rw [← div_le_one hd,span_ratio he.1]
    exact Real.sqrt_le_one.mpr he.2
  have h₁ : Real.cosh (z/span η) ≤ Real.cosh 3 := by
    rw [Real.cosh_le_cosh,abs_div,abs_of_pos hd,abs_of_pos (by norm_num : (0:ℝ)<3),
      div_le_iff₀ hd]
    exact hz.trans (mul_le_mul_of_nonneg_left h₀ (by norm_num))
  have ht : 2*minimum ≤ decay (span η) z := by
    rw [minimum,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact inv_anti₀ (Real.cosh_pos _) h₁
  unfold ψ LocalPDE.cutoff
  linarith only [hε,ht]

lemma weight_lower (he : η ∈ Ioc 0 1) (hε : decay (span η) (Picard.reach η) ≤ minimum)
    (hz : |z| ≤ core η) (c T) : minimum*insideMin ≤ weight η c T T z :=
  mul_le_mul (inside_static he hε hz) (inside_front he.1 hz c T)
    insideMin_pos.le (minimum_pos.trans_le (inside_static he hε hz)).le

end Stability
end DelayedHopf
