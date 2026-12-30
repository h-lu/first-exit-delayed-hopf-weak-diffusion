module

public import HopfSolutions.Proof.CompareExponent

/-! Conversion of the mass estimate to an exponentially accurate field. -/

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

def factor (K H D : ℝ) := 4*(2+(K+1)^2+(2*H+4*D^2))

structure Tolerance (η B K H D : ℝ) : Prop where
  pos : 0 < η
  small : η ≤ 1
  edge : ∀ r, (B+1)*η ≤ r → decay (η^2) r ≤ Real.exp (-B/η)
  power : factor K H D / η^2 * Real.exp (-3/η) ≤ Real.exp (-2/η)

theorem tolerance (B K H D : ℝ) : ∀ᶠ η in 𝓝[>] (0:ℝ), Tolerance η B K H D := by
  filter_upwards [eta_small,edge_small B,Spectral.absorb (factor K H D) 2 2] with η he hr hp
  exact ⟨he.1,he.2.1,hr,by convert hp using 1; norm_num⟩

lemma Tolerance.trace (p : Tolerance η B K H D) (hr : r ∈ Icc 0 1)
    (hw : decay (η^2) r ≤ 1/2) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hb : ∀ x ∈ Icc (-r) r, ‖(u-v) x‖ ≤ K+1)
    (he : mass (η^2) r (u-v) ≤ Real.exp (-3/η)^2)
    (hg : half (η^2) r (grad (η^2) u) ≤ H)
    (hd : ∀ x ∈ Icc (-r) r, ‖grad (η^2) v x‖ ≤ D) :
    ‖(u-v) 0‖ ≤ Real.exp (-1/η) := by
  have ep := p.pos
  have hh := (half_sub hr.1 hu hv (η^2)).trans
    (add_le_add (mul_le_mul_of_nonneg_left hg zero_le_two)
      (mul_le_mul_of_nonneg_left (half_bound hr.1 hv hd) zero_le_two))
  have ht := point (sq_pos_of_pos ep) hr.1 hw (hu.sub hv) hb (Real.exp_pos _) he hh
  have hi : η^2 * ‖(u-v) 0‖^2 ≤ factor K H D * Real.exp (-3/η) := by
    refine ht.trans ?_
    unfold factor
    rw [mul_right_comm 4 _ (Real.exp _)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_right hr.2 (sq_nonneg (K+1)),
      mul_le_mul_of_nonneg_right hr.2 (sq_nonneg D)]
  have hs : ‖(u-v) 0‖^2 ≤ Real.exp (-1/η)^2 := by
    rw [sq (Real.exp _),← Real.exp_add,show -1/η + -1/η = -2/η by ring]
    refine le_trans ?_ p.power
    rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos ep),mul_comm]
    exact hi
  exact le_of_sq_le_sq hs (Real.exp_pos _).le

end LocalPDE
end DelayedHopf
