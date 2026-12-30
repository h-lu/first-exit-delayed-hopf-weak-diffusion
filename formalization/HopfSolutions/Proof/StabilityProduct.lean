module

public import HopfSolutions.Proof.StabilityCutoff

/-! The product of moving and stationary cutoffs meets the weighted energy hypotheses. -/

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

def weight (η c T t z : ℝ) := (ψ η z)*(front η c T t z)
def weightD (η c T t z : ℝ) := √η*slope (span η) z*(front η c T t z)+(ψ η z)*frontD η c T t z

lemma weight_cont (η c T t) : Continuous (weight η c T t) :=
  (cutoff_cont ..).mul (front_smooth η c T t).continuous

lemma weightD_cont (η c T t) : Continuous (weightD η c T t) :=
  ((continuous_const.mul (slope_cont _)).mul (front_smooth η c T t).continuous).add
    ((cutoff_cont ..).mul (frontD_cont ..))

lemma weight_deriv (he : 0 < η) (c T t z) :
    HasDerivAt (weight η c T t) ((weightD η c T t z)/(η^2)) z := by
  have hd := (cutoff_deriv (span_pos he) (Picard.reach η) z).mul (front_space he c T t z)
  convert hd using 1
  · rfl
  rw [weightD,← span_ratio he,ψ]
  field_simp

lemma weight_valid (he : η ∈ Ioc 0 1) (hε : decay (span η) (Picard.reach η) ≤ η^16)
    (hz : z ∈ Icc (-(Picard.reach η)) (Picard.reach η)) (c T t) : Weight η (weight η c T t z) (weightD η c T t z) (leak η c T t z) := by
  have hf := front_pos η c T t z
  have hm := front_le η c T t z
  have hu := ψ_range hz
  have hw : (weight η c T t z) ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hu.1 hf.le,(mul_le_of_le_one_right hu.1 hm).trans hu.2⟩
  refine ⟨hw,leak_range ..,?_⟩
  have h₁ : |slope (span η) z| ≤ (ψ η z)+η^16 :=
    (slope_bound ..).trans (by unfold ψ LocalPDE.cutoff; linarith)
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hu.1,abs_of_pos hf,abs_of_nonneg (Real.sqrt_nonneg _)]
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg η)) hf.le
  apply (add_le_add hh (mul_le_mul_of_nonneg_left (frontD_le ..) hu.1)).trans
  unfold weight
  have h₂ := mul_le_of_le_one_left (pow_nonneg he.1.le 16) (Real.sqrt_le_one.mpr he.2)
  linarith only [(mul_le_of_le_one_right (mul_nonneg (Real.sqrt_nonneg η)
    (pow_nonneg he.1.le 16)) hm).trans h₂]

end Stability
end DelayedHopf
