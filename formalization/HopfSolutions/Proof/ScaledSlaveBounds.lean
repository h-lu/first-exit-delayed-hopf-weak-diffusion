module

public import HopfSolutions.Proof.ScaledStage

/-! Projection, diffusion and detuning on the support of the third harmonics. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Scaled

open Passage Tracks Growth Spectral Carrier

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ R₀ x y w Y : ℝ}
variable {t z : ℂ} {i : Channel} {j : Side} {p : Patch} {F₀ : Frame}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad}
variable {m d : ℕ} {n l : ℤ} {q : Bool} {J U V : Jet} {f g : Field.Series} {P Q : Field.Packet}


lemma Mass.smaller (h : Mass m w J B) (hr : 0 ≤ r) (hs : r ≤ w) : Mass m r J B := by
  refine ⟨h.lines,fun i S => le_trans ?_ (h.bound i S)⟩
  exact Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
    (pnorm_mono _ _ hr hs) (freq_pos _).le

lemma Mass.at_three (h : Mass m R J B) (hc : 0 ≤ C)
    (ho : ∀ i n, |n| ≠ 3 → U i n = 0) (hr : 0 ≤ R)
    (hv : ∀ i n, |n| = 3 → pnorm m w (U i n) ≤ C * pnorm m R (J i n)) :
    Mass m w U (C*B) := by
  constructor
  · intro i d
    apply summable_of_ne_finset_zero (s := {3,-3})
    intro n hn
    have hh : |n| ≠ 3 := by simpa [abs_eq (by decide : (0:ℤ) ≤ 3)] using hn
    simp [line,ho _ _ hh]
  intro i S
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.bound i S) hc)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  rw [mul_left_comm C]
  apply mul_le_mul_of_nonneg_left _ (freq_pos n).le
  by_cases hn : |n| = 3
  · exact hv i n hn
  change pnorm m w (U i n) ≤ _
  rw [ho _ _ hn,pnorm_zero]
  exact mul_nonneg hc (pnorm_nn hr _ _)

namespace Stage
variable (h : Stage a b η χ t κ w r K P Q J)
include h

lemma detune (X : Space) :
    Mass (bigDegree b η) w (restLinear a η χ X (bigDegree b η) t (slave a η χ P))
      (K * (8*K^4 * η * amp r^3)) := by
  apply (h.S.smaller h.radius.le h.wk).at_three h.toBudget.Kpos.le _ h.radius.le
  · intro i n hn
    rw [restLinear,pnorm_scale]
    exact mul_le_mul_of_nonneg_right (h.slope.three _ _ _ _ _ hn) (pnorm_nn h.radius.le _ _)
  intro i n hn
  rw [restLinear,slave_off hn,smul_zero]

lemma space :
    Mass (bigDegree b η) w (spaceJet a η (bigDegree b η) (slave a η χ P))
      (K * (8*K^4 * η * amp r^3)) := by
  apply h.S.at_three h.toBudget.Kpos.le _ h.wp.le
  · intro i n hn
    apply (analytic_cost h.room h.scale h.range.small h.radius.le h.spare hn.le i
      (le_refl (pnorm (bigDegree b η) (κ*r/2) (slave a η χ P i n)))).trans
    apply mul_le_mul_of_nonneg_right _ (pnorm_nn h.wp.le _ _)
    apply (mul_le_mul_of_nonneg_right h.cost (div_nonneg h.range.ep.le h.range.rp.le)).trans
    exact mul_le_of_le_one_right h.toBudget.Kpos.le ((div_le_one h.range.rp).mpr h.range.small)
  intro i n hn
  rw [spaceJet,slave_off hn]
  have hz : project (bigDegree b η) 0 = 0 := by funext d; simp [project]
  simp [hz,spaceTerm,spatial,show gradient 0 = 0 by funext d; simp [gradient]]

lemma diff (hp : Each (bigDegree b η) w (carriers η J - P) (provisional η r)) :
    Mass (bigDegree b η) w (part true η J-duo 1 P) ((4+K)*provisional η r) := by
  rw [part_true,add_sub_right_comm,← duo_sub]
  apply ((hp.one h.radius.le).add h.high h.radius.le).mono
  rw [add_mul,mul_assoc K]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h.range.relax h.toBudget.Kpos.le)
end Stage


def slaveFee (K : ℝ) :=
  K * (3*(4*K)^2*(4+K) + 3*K^3) + K*(8*K^4) + K*(8*K^4) + 24*K^4

lemma slaveFee_nn (hk : 0 ≤ K) : 0 ≤ slaveFee K := by unfold slaveFee; positivity

lemma Range.eta_cube (h : Range η r) : η^3 ≤ η := by
  simpa using pow_le_pow_of_le_one h.ep.le h.eta (by decide : 1 ≤ 3)

lemma Range.fifth (h : Range η r) :
    η*amp r^5 ≤ fraction η r^3 * amp r^3 := by
  have ht := mul_le_mul_of_nonneg_right h.relax (sq_nonneg (amp r))
  unfold improved provisional at ht
  linarith only [ht]

namespace Stage
variable (h : Stage a b η χ t κ w r K P Q J)
include h

lemma beta_diff (hp : Each (bigDegree b η) w (carriers η J - P) (provisional η r)) :
    Mass (bigDegree b η) w (betaLoad χ (reaction η true J - cubic (duo 1 P)))
      (K * (3*(4*K)^2*(4+K) + 3*K^3) * (fraction η r^3 * amp r^3)) := by
  have hK := h.toBudget.Kpos
  have he := h.range.ep
  have ha := h.range.ap
  have hf := h.range.fp
  have ho := h.odd.mono (show K*amp r ≤ 4*(K*amp r) by linarith [mul_pos hK ha])
  have ht := ho.difference (h.base.one h.radius.le) (h.diff hp) h.radius
  have hee := (h.even.tangent h.odd h.radius).smul ((η:ℂ)^3)
  simp only [reaction,ite_true,add_sub_right_comm (cubic (part true η J))]
  apply ((ht.add hee h.radius.le).by_beta h.phase).mono
  rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg he.le]
  have hu : η^3 * amp r ≤ fraction η r^3 * amp r^3 :=
    (mul_le_mul h.range.eta_cube (range_factors h.range).2 ha.le he.le).trans
      ((mul_le_mul_of_nonneg_left (h.range.a_pow (show 3 ≤ 5 by decide)) he.le).trans
        h.range.fifth)
  unfold provisional
  linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ K^4 by positivity)]

lemma load (hp : Each (bigDegree b η) w (carriers η J - P) (provisional η r)) (X : Space) :
    Mass (bigDegree b η) w (slaveLoad a η χ X (bigDegree b η) t P Q J)
      (slaveFee K * (fraction η r^3 * amp r^3)) := by
  have hK := h.toBudget.Kpos
  have hh := h.radius.le
  apply ((((h.beta_diff hp).add (h.detune X) hh).add h.space hh).sub h.SD hh).mono
  have ht := (mul_le_mul_of_nonneg_left (h.range.a_pow (show 3 ≤ 5 by decide))
    h.range.ep.le).trans h.range.fifth
  unfold slaveFee
  linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ K^5 by positivity),
    mul_le_mul_of_nonneg_left h.range.fifth (show 0 ≤ K^4 by positivity)]
end Stage
end Scaled
end DelayedHopf
