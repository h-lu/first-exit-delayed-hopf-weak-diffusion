module

public import HopfSolutions.Proof.StabilityBalance

/-! A two-sided moving weight centered at the terminal spatial point. -/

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

def side (η c T t z : ℝ) := Real.exp (z/(η^2)-c*(T-t))

def front (η c T t z : ℝ) := (1+(side η c T t z)+(side η c T t (-z)))⁻¹

def leak (η c T t z : ℝ) := 1-(front η c T t z)

lemma side_pos (η c T t z) : 0 < (side η c T t z) := Real.exp_pos _

lemma front_pos (η c T t z) : 0 < (front η c T t z) :=
  inv_pos.mpr (add_pos (add_pos zero_lt_one (side_pos ..)) (side_pos ..))

lemma front_le (η c T t z) : (front η c T t z) ≤ 1 :=
  inv_le_one_of_one_le₀ ((le_add_of_nonneg_right (side_pos ..).le).trans
    (le_add_of_nonneg_right (side_pos ..).le))

lemma leak_range (η c T t z) : (leak η c T t z) ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (front_le ..),sub_le_self _ (front_pos ..).le⟩

lemma leak_eq (η c T t z) : (leak η c T t z) = ((side η c T t z)+(side η c T t (-z)))*(front η c T t z) := by
  have h₁ := side_pos η c T t z
  have h₂ := side_pos η c T t (-z)
  unfold leak front
  field_simp
  ring

lemma front_smooth (η c T t) : ContDiff ℝ 2 (front η c T t) := by
  unfold front side
  fun_prop (disch := intro _; positivity)

lemma front_cont (η c T z) : Continuous (fun t => (front η c T t z)) := by
  unfold front side
  fun_prop (disch := intro _; positivity)

lemma leak_cont (η c T t) : Continuous (leak η c T t) :=
  continuous_const.sub (front_smooth η c T t).continuous

end Stability
end DelayedHopf
