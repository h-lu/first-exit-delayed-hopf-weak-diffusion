module

public import HopfSolutions.Proof.Pace

/-! An auxiliary exponential weight for the low modes. Only the estimate spends half of the given source width. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Late


open Cells
variable {a : Data} {η r : ℝ}

def lowWeight (a : Data) := Contour.base {a with σ := a.σ/2}
def budget (a : Data) := max (mix a) (embed (a.σ/2))

lemma budget_one (a : Data) : 1 ≤ budget a := (mix_one _).trans (le_max_left ..)
lemma budget_pos (a : Data) : 0 < budget a := zero_lt_one.trans_le (budget_one _)

lemma low_pos (a : Data) (j : ℤ) : 0 < lowWeight a j := Contour.base_pos _ _

lemma base_low (ha : a.Valid) (j : ℤ) : Contour.base a j ≤ lowWeight a j := by
  unfold lowWeight Contour.base
  dsimp only
  gcongr
  exact half_le_self ha.σ_pos.le

lemma low_decay (a : Data) (j : ℤ) : lowWeight a j ≤ Initial.decay (a.σ/2) j :=
  div_le_self (Real.exp_pos _).le (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _)))

lemma decay_low (ha : a.Valid) (j : ℤ) :
    Initial.decay a.σ j ≤ embed a.σ * lowWeight a j := by
  have hh : (1+|(j:ℝ)|)^3 ≤ embed a.σ*Real.exp (a.σ/2*|(j:ℝ)|) :=
    (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) (by decide : 3 ≤ 4)).trans
      ((pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg (j:ℝ)]) 4).trans
        (exp_weight ha.σ_pos (abs_nonneg _)))
  unfold Initial.decay lowWeight Contour.base
  dsimp only
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans_eq
  rw [mul_left_comm,← Real.exp_add]
  ring_nf

lemma mixed (ha : a.Valid) (hn : 0 < N a η) (hr : r ∈ Icc 0 (a.σ/4)) :
    Cells.Mixed (lowWeight a) (E a η r) (budget a) := by
  have hv : Data.Valid {a with σ := a.σ/2} :=
    ⟨ha.1,ha.2.1,ha.μ_pos,half_pos ha.σ_pos,ha.2.2.2.2⟩
  have hm := source_mixed ha hn (r := r) ⟨hr.1,by linarith [hr.2,ha.σ_pos]⟩
  refine ⟨budget_one _,(source_cover hv).mono
    (((le_max_right ..).trans (le_max_left ..)).trans (le_max_left ..)),
    hm.hi.mono (le_max_left ..),fun j => ?_⟩
  exact (low_decay a j).trans ((exp_in_E (half_pos ha.σ_pos)
    ⟨hr.1,by linarith [hr.2]⟩ (depth_zero hn j) (radius_center hn j)).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (E_pos ..).le))

def s (η : ℝ) := η * Real.sqrt η

lemma s_pos (he : 0 < η) : 0 < s η := by unfold s; positivity

lemma s_eq (he : 0 < η) : Real.sqrt η*s η = η^2 := by
  rw [s,mul_left_comm,Real.mul_self_sqrt he.le,sq]

lemma s_sq (he : 0 < η) : s η ^ 2 = η^3 := by
  rw [s,mul_pow,Real.sq_sqrt he.le]; ring

lemma s_small (he : η ∈ Ioc 0 1) : s η ≤ η :=
  mul_le_of_le_one_right he.1.le (Real.sqrt_le_one.mpr he.2)

end Late
end DelayedHopf
