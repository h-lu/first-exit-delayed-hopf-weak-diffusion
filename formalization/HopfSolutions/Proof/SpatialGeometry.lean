module

public import HopfSolutions.Proof.SpatialAcross

/-! Uniform gap increments on real lifts and the exponential factor across a short arc. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Spatial

open Peak
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X Y : Space} {u : Trajectory} {i : Side} {j n : ℤ} {d m : ℕ} {e : Extraction}
variable {P h ε δ C H h₀ h₁ g₀ C₀ C₁ C₅ K₀ K₁ M₀ M₁ D₀ ρ₀ : ℝ}
variable {V : Variations} {J : Covers} {F G : Waves}
variable {f g : Space → ℝ} {S : Set Space}

def Step (a : Data) (b : Setup) (η R K : ℝ) :=
  ∀ x : ℝ, (x:Space) ∈ (sublevel a η b.g₀) → ∀ y : ℝ, |y-x| ≤ R*η →
    arrival a η y ≠ ⊤ ∧ |(gap a η) y-(gap a η) x| ≤ K*η

lemma scale (B : ℝ) (hr : 0 < r) : ∀ᶠ η in 𝓝[>] (0:ℝ), B*η < r :=
  (eta_tendsto.const_mul B).eventually_lt_const (by simpa)

lemma steps (hl : Lattice a b.g₀) (hR : 0 < R) :
    ∃ K > (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), Step a b η R K := by
  obtain ⟨r,M,hr,hm,hh⟩ := Clock.local_lattice hl
  refine ⟨2*M/r*R,by positivity,?_⟩
  filter_upwards [hh,scale R hr] with η h₀ h₁ x hx y hy
  have ht := Clock.sublevel_mono a η (by linarith [hl.1] : b.g₀ ≤ 3*b.g₀) hx
  obtain ⟨hf,hg⟩ := h₀.gap_le hr ht (hy.trans_lt h₁)
  rw [mul_assoc (2*M/r)]
  exact ⟨hf,hg.trans (mul_le_mul_of_nonneg_left hy (by positivity))⟩

lemma slope_ratio (ha : a.Valid) (he : 0 < η) (hd : (gap a η) Y-(gap a η) X ≤ K*η) (h) :
    Logistic.slope a η h X ≤ Real.exp (a.p*K)*Logistic.slope a η h Y := by
  rw [Logistic.slope,Logistic.slope,← Real.exp_add,Real.exp_le_exp,← mul_add]
  apply mul_le_mul_of_nonneg_left _ ha.p_pos.le
  rw [← sub_le_iff_le_add,← sub_div,div_le_iff₀ he]
  linarith only [hd]

lemma raw_ratio (ha : a.Valid) (he : 0 < η) (hd : (gap a η) Y-(gap a η) X ≤ K*η)
    (hc : 0 ≤ c) (hz : ‖((signal a b η χ u) X).1‖ ≤ c*‖((signal a b η χ u) Y).1‖) (h) :
    Logistic.raw a b η χ u .mixed h X ≤
      c*Real.exp (a.p*K)*Logistic.raw a b η χ u .mixed h Y := by
  have ht := mul_le_mul_of_nonneg_left hz (Real.exp_pos b.Kstar).le
  apply (mul_le_mul ht (slope_ratio ha he hd h) (Real.exp_pos _).le (by positivity)).trans_eq
  simp only [Logistic.raw,amplitude]
  ring

end Spatial
end DelayedHopf
