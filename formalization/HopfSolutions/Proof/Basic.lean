module

public import HopfStatements.Core
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Consequences of the fixed-data restrictions and the slow-time convention. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf
namespace Data.Valid

variable {a : Data} (ha : a.Valid)
include ha

lemma R_pos : 0 < a.R := ha.1
lemma D_pos : 0 < a.D := ha.1.trans ha.2.1
lemma μ_pos : 0 < a.μ := ha.2.2.1
lemma σ_pos : 0 < a.σ := ha.2.2.2.1
lemma p_pos : 0 < a.p := div_pos ha.R_pos ha.D_pos
lemma p_lt_q : a.p < a.q := ha.2.2.2.2.1
lemma q_lt_one : a.q < 1 := ha.2.2.2.2.2.1
lemma p_lt_one : a.p < 1 := ha.p_lt_q.trans ha.q_lt_one
lemma p_mem : a.p ∈ Ioo (0 : ℝ) 1 := ⟨ha.p_pos, ha.p_lt_one⟩
lemma one_lt_T : 1 < a.T := ha.2.2.2.2.2.2.1
lemma T_pos : 0 < a.T := zero_lt_one.trans ha.one_lt_T
lemma c_pos : 0 < a.c := by
  unfold Data.c
  nlinarith [ha.p_pos, ha.p_lt_one]
lemma H_pos : 0 < a.H := Real.sqrt_pos.2 (div_pos (by linarith [ha.σ_pos]) (Real.sqrt_pos.2 ha.D_pos))
lemma M_pos : 0 < a.M := div_pos ha.H_pos (Real.sqrt_pos.2 ha.c_pos)
lemma B_pos : 0 < a.B := mul_pos ha.c_pos ha.M_pos
lemma Y_pos : 0 < a.Y := div_pos Real.pi_pos (by linarith [ha.M_pos])
lemma M_sq : a.M ^ 2 * a.c = a.H ^ 2 := by
  unfold Data.M
  rw [div_pow, Real.sq_sqrt ha.c_pos.le, div_mul_cancel₀ _ ha.c_pos.ne']
lemma H_sq : a.H ^ 2 * Real.sqrt a.D = 2 * a.σ := by
  unfold Data.H
  have h := Real.sqrt_pos.2 ha.D_pos
  rw [Real.sq_sqrt (div_pos (by linarith [ha.σ_pos]) h).le, div_mul_cancel₀ _ h.ne']
lemma D_mul_p : a.D * a.p = a.R := mul_div_cancel₀ _ ha.D_pos.ne'
omit ha in
lemma Λ_ne : a.Λ ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp [Data.Λ] at this
lemma zero_mem : 0 ∈ a.window := ⟨neg_nonpos.mpr ha.T_pos.le, by linarith [ha.p_pos]⟩
lemma start_mem : -a.T ∈ a.window := ⟨le_rfl, by linarith [ha.T_pos, ha.p_pos]⟩
lemma fhat_pos (j : ℤ) : 0 < fhat a j := by
  have := ha.μ_pos
  unfold fhat
  positivity
lemma plateau_gt {η : ℝ} (hη : 0 < η) : a.p < plateau a η :=
  lt_add_of_pos_right _ (mul_pos ha.B_pos hη)
lemma plateau_pos {η : ℝ} (hη : 0 < η) : 0 < plateau a η :=
  ha.p_pos.trans (ha.plateau_gt hη)
lemma zeta_eq (η : ℝ) (j : ℤ) :
    zeta a η j = Complex.I + eps η * (a.R - Complex.I * a.D) * (j : ℂ) ^ 2 := by
  have hp : (a.D : ℂ) * a.p = a.R := by exact_mod_cast ha.D_mul_p
  unfold zeta omega
  push_cast
  rw [← hp]
  ring

end Data.Valid

lemma eps_pos {η : ℝ} (hη : 0 < η) : 0 < eps η := pow_pos hη _

lemma L_eq (η : ℝ) : L η = -Real.log η := by
  simp [L, one_div]

lemma tendsto_L : Tendsto L (𝓝[>] (0 : ℝ)) atTop := by
  simp_rw [funext L_eq]
  exact tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsGT_zero

lemma tendsto_eta_L : Tendsto (fun η : ℝ => η * L η) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simpa [L_eq, mul_neg, mul_comm] using (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).neg

lemma slow_mono {a : Data} {η : ℝ} (hη : 0 < η) : StrictMono (slow a η) :=
  fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left h (pow_pos hη 3)) _

lemma linear_exponent {a : Data} (ha : a.Valid) (η s : ℝ) (j : ℤ) :
    (s : ℂ) - zeta a η j =
      (s - Complex.I) - eps η * (a.R - Complex.I * a.D) * (j : ℂ) ^ 2 := by
  rw [ha.zeta_eq]
  ring

end DelayedHopf
