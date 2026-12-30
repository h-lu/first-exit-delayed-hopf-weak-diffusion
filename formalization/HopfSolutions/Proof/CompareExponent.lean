module

public import HopfSolutions.Proof.CompareShift
public import HopfSolutions.Proof.SpectralExponent
public import HopfSolutions.Proof.TriangleRoom

/-! Exponential smallness after propagation over the full slow-time interval. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace LocalPDE

open DampingEnergy
variable {a : Data} {b : Setup} {η χ χ₀ δ γ ε A B C D M K L l r s t x y R H q h : ℝ}
variable {u v w g f : ℝ → ℂ} {P Q U V : ℝ → ℝ → ℂ} {X : Space} {u₀ : Trajectory}

def reserve (a : Data) (χ₀ K : ℝ) := loss a (lipCost a χ₀ K) (K+1)*Passage.span a+3

lemma reserve_large (ha : a.Valid) (χ₀ K : ℝ) : 1 ≤ reserve a χ₀ K := by
  unfold reserve
  have := mul_pos (loss_pos ha (lipCost_nn a χ₀ K) (K+1)) (Passage.span_pos ha)
  linarith

lemma exp_half (he : 0 < η) (hu : η ≤ 1) (hb : 1 ≤ B) :
    Real.exp (-B/η) ≤ 1/2 := by
  rw [neg_div,Real.exp_neg,one_div]
  apply inv_anti₀ (by norm_num)
  have hv : 1 ≤ B/η := (one_le_div he).mpr (hu.trans hb)
  linarith [Real.add_one_le_exp (B/η)]

lemma edge_small (B : ℝ) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ r, (B+1)*η ≤ r → decay (η^2) r ≤ Real.exp (-B/η) := by
  filter_upwards [eta_small,Spectral.absorb 2 B 0] with η he hh r hr
  have ep := he.1
  have h : -r/η^2 ≤ -(B+1)/η := by
    rw [div_le_div_iff₀ (by positivity) ep]
    linarith only [mul_le_mul_of_nonneg_right hr ep.le]
  exact (decay_exp ..).trans ((mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr h) zero_le_two).trans (by simpa using hh))

lemma energy_small (p : Error a (η^2) l h r (K+1) (lipCost a χ₀ K)
    (Real.exp (-B/η)) U V) (he : 0 < η)
    (hb : reserve a χ₀ K ≤ B) (hr : 4*r ≤ 1)
    (hd : h-l ≤ η^3*Passage.span a) (ht : t ∈ Icc l h) :
    mass (η^2) r (U t) ≤ Real.exp (-3/η)^2 := by
  refine (p.evolve ht).trans ?_
  have hx := mul_le_of_le_one_left (sq_nonneg (Real.exp (-B/η))) hr
  refine (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le).trans ?_
  rw [sq (Real.exp _),sq (Real.exp _),← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have hc := loss_pos p.valid p.cost (K+1)
  have hv := mul_le_mul_of_nonneg_left ((sub_le_sub ht.2 le_rfl).trans hd) hc.le
  unfold reserve at hb
  field_simp
  linarith only [hv,mul_le_mul_of_nonneg_right hb (show 0 ≤ η^3 by positivity)]

end LocalPDE
end DelayedHopf
