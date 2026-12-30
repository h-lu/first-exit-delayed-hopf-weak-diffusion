module

public import HopfSolutions.Proof.StabilityFront

/-! Exact transport of the moving weight and its spatial derivative in fast units. -/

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

lemma side_time (η c T t z) :
    HasDerivAt (fun t => (side η c T t z)) (c*(side η c T t z)) t := by
  have hh := (((((hasDerivAt_id' t).const_sub T).const_mul c).const_sub (z/(η^2)))).exp
  convert hh using 1
  · rfl
  unfold side
  ring

lemma front_time (η c T t z) :
    HasDerivAt (fun t => (front η c T t z)) (-c*(leak η c T t z)*(front η c T t z)) t := by
  have h₁ := side_pos η c T t z
  have h₂ := side_pos η c T t (-z)
  have hp : 1+(side η c T t z)+(side η c T t (-z)) ≠ 0 := by positivity
  have hh := (((side_time η c T t z).const_add 1).add (side_time η c T t (-z))).inv hp
  convert hh using 1
  · rfl
  rw [leak_eq,front]
  simp only [Pi.add_apply]
  field_simp

def frontD (η c T t z : ℝ) := ((side η c T t (-z))-(side η c T t z))*(front η c T t z)^2

lemma front_space (he : 0 < η) (c T t z) :
    HasDerivAt (front η c T t) (frontD η c T t z/(η^2)) z := by
  have h₁ := side_pos η c T t z
  have h₂ := side_pos η c T t (-z)
  have hh := ((((hasDerivAt_id' z).div_const (η^2)).sub_const (c*(T-t))).exp.const_add 1).add
    ((((hasDerivAt_id' z).neg.div_const (η^2)).sub_const (c*(T-t))).exp)
  have hp : 1+(side η c T t z)+(side η c T t (-z)) ≠ 0 := by positivity
  convert hh.inv hp using 1
  · rfl
  unfold frontD front side
  simp only [Pi.neg_apply,Pi.add_apply]
  field_simp
  ring

lemma frontD_le (η c T t z) : |frontD η c T t z| ≤ (leak η c T t z)*(front η c T t z) := by
  rw [frontD,abs_mul,abs_of_nonneg (sq_nonneg (front η c T t z)),leak_eq,mul_assoc,← sq]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact (abs_sub_le_iff.mpr ⟨by linarith only [side_pos η c T t z],
    by linarith only [side_pos η c T t (-z)]⟩)

end Stability
end DelayedHopf
