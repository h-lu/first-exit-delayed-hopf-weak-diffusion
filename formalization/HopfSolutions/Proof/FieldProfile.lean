module

public import HopfSolutions.Proof.FieldEstimate

/-! A common weight for the relative carrier error, the polar remainder, and the shift. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Field

open Branch Taylor Carrier

variable {a : Data} {η χ χ₀ r R K B C H θ δ ε R₀ : ℝ} {t z w e : ℂ}
variable {i : Channel} {j : Side} {Y X : Space} {A : Waves} {W : Space → Factors}
variable {u v h b D : Quad} {y : ℝ} {f g : ℝ → ℂ} {n m : ℕ}
variable {L N : ℝ} {U : ℝ → Quad}


open Hyperbolic

def weight (η r : ℝ) := cube r + Real.sqrt (η/r)

lemma weight_le (he : 0 < η) (h : η ≤ r) (hr : r ≤ 1) : weight η r ≤ 2 := by
  have hp := he.trans_le h
  have h₁ : cube r ≤ 1 := Real.rpow_le_one hp.le hr (by norm_num)
  have h₂ : Real.sqrt (η/r) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt ((div_le_one hp).mpr h)
  unfold weight
  linarith

lemma weight_pos (hr : 0 < r) (η : ℝ) : 0 < weight η r :=
  add_pos_of_pos_of_nonneg (cube_pos hr) (Real.sqrt_nonneg _)

lemma weight_radius (hr : 0 < r) (hu : r ≤ 1) (η : ℝ) : r ≤ weight η r :=
  (le_cube hr hu).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))

lemma weight_ratio (he : 0 < η) (hr : η ≤ r) : η/r ≤ weight η r := by
  have hp := he.trans_le hr
  have hu : η/r ≤ 1 := (div_le_one hp).mpr hr
  have h₁ := Real.sq_sqrt (div_nonneg he.le hp.le)
  have h₂ : Real.sqrt (η/r) ≤ 1 := by simpa using Real.sqrt_le_sqrt hu
  apply le_trans _ (le_add_of_nonneg_left (cube_nonneg hp.le))
  nlinarith [Real.sqrt_nonneg (η/r)]

def charge (a : Data) (χ₀ K B C H : ℝ) := (1+χ₀)*(16*H)+fee a χ₀ K B C

def capacity (a : Data) (χ₀ K B C H L N : ℝ) :=
  let D := diagBound a χ₀ K
  let M := charge a χ₀ K B C H
  max (D*(3+2*L)) (max (2*D*(M+L)) (4*D*N*(2*M+4)))

lemma capacity_pos (hK : 0 < K) (hL : 0 < L) (a : Data) (χ₀ B C H N : ℝ) :
    0 < capacity a χ₀ K B C H L N :=
  lt_max_of_lt_left (mul_pos (diagBound_pos a χ₀ hK) (by positivity))

lemma corrector_bound (a : Data) (χ₀ : ℝ) :
    ∃ L > (0:ℝ), ∀ χ, |χ| ≤ χ₀ → ∀ i j, ‖correctorVector a χ i j‖ ≤ L := by
  obtain ⟨L,hL⟩ := isCompact_Icc.bddAbove_image (K := Icc (-χ₀) χ₀)
    (correction_cont a).norm.continuousOn
  exact ⟨max 1 L,lt_max_of_lt_left zero_lt_one,fun χ hχ i j =>
    (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans
      ((show ‖correctorVector a χ‖ ≤ L from hL ⟨_,abs_le.mp hχ,rfl⟩).trans (le_max_right ..)))⟩

variable (q : Tip a η χ χ₀ K R₀ B C H δ θ r R A W X z t)
include q

lemma charge_le : expense a χ₀ K B C H η r ≤ charge a χ₀ K B C H * weight η r := by
  have := q.inputs.cap
  have := q.small.cf
  have := q.small.log
  have := (abs_nonneg _).trans q.phase
  have := (abs_nonneg _).trans q.gamma
  have := cube_pos q.sector.pos
  have := cube_pos (by norm_num : 0 < (4:ℝ))
  have h1 : 0 ≤ fee a χ₀ K B C := by unfold fee; positivity
  unfold charge expense weight
  rw [add_mul ((1+χ₀)*(16*H)),mul_assoc (1+χ₀)]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (by positivity)) (by positivity)) (by positivity)
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) h1

lemma bound_le : bound a χ₀ K B C H η r ≤ (2*charge a χ₀ K B C H+4)*weight η r := by
  rw [bound,mul_div_assoc]
  linarith only [charge_le q,weight_ratio q.ep q.er,weight_radius q.sector.pos q.small.one η]

end Field
end DelayedHopf
