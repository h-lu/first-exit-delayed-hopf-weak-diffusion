module

public import HopfSolutions.Proof.BeamPhase

/-! Band geometry for the slowly varying and both incident packets. Separation beats every power. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Initial


open Band
variable {a : Data} {η : ℝ} {n m : ℤ}

lemma separated {q : ℤ} (hm : m ∈ offsets a η) (hq : q ≠ 0) (hn : |n| ≤ |q|+1) :
    N a η + |n| + |m| ≤ 8*|q*N a η+m| := by
  have ho := mem_offsets.mp hm
  have hu : 1 ≤ |q| := Int.add_one_le_iff.mpr (abs_pos.mpr hq)
  have := abs_nonneg m
  have hp : 1 ≤ N a η := by omega
  have h : |q| * N a η ≤ |q*N a η+m|+|m| := by
    simpa only [add_neg_cancel_right,abs_mul,abs_neg,abs_of_pos (show 0 < N a η by omega)]
      using abs_add_le (q*N a η+m) (-m)
  have h₁ : |q| ≤ |q| * N a η := le_mul_of_one_le_right (abs_nonneg _) hp
  have h₂ : N a η ≤ |q| * N a η := le_mul_of_one_le_left (by omega) hu
  omega

lemma distant_zero (hm : m ∈ offsets a η) (hn : n ≠ 0) :
    (N a η:ℝ) + |(n:ℝ)| + |(m:ℝ)| ≤ 8*|((n*N a η+m:ℤ):ℝ)| := by
  exact_mod_cast separated hm hn (show |n| ≤ |n|+1 by omega)

lemma distant_peak (hm : m ∈ offsets a η) (hn : |n| ≠ 1) :
    (N a η:ℝ) + |(n:ℝ)| + |(m:ℝ)| ≤ 8*|gap a η (n*N a η+m)| := by
  unfold gap
  suffices N a η + |n| + |m| ≤ 8 * |(|n*N a η + m| - N a η)| by exact_mod_cast this
  have hq : n ≠ 1 ∧ n ≠ -1 := ⟨by rintro rfl; simp at hn,by rintro rfl; simp at hn⟩
  rcases le_total 0 (n*N a η + m) with h|h
  · rw [abs_of_nonneg h,show n*N a η+m-N a η = (n-1)*N a η+m by ring]
    exact separated hm (by omega) (by
      have t := abs_sub_abs_le_abs_sub n 1
      rw [abs_one] at t
      omega)
  · rw [abs_of_nonpos h,show -(n*N a η+m)-N a η = -((n+1)*N a η+m) by ring,abs_neg]
    exact separated hm (by omega) (by
      have t := abs_sub_abs_le_abs_sub n (-1)
      rw [abs_neg,abs_one,sub_neg_eq_add] at t
      omega)

lemma outside_zero (hm : m ∉ offsets a η) :
    (N a η:ℝ) + |((0:ℤ):ℝ)| + |(m:ℝ)| ≤ 8*|(m:ℝ)| := by
  rw [mem_offsets] at hm
  exact_mod_cast (show N a η + |(0:ℤ)| + |m| ≤ 8*|m| by rw [abs_zero]; have := abs_nonneg m; omega)

lemma adjacent_peak (i : Side) (hm : m ∈ offsets a η) :
    |gap a η (i.sign*N a η+m)| = |(m:ℝ)| := by
  unfold gap
  cases i with
  | plus =>
    have hp : 0 < ((N a η + m:ℤ):ℝ) := by exact_mod_cast pos_offset hm
    rw [Side.sign,one_mul,abs_of_pos hp,Int.cast_add,add_sub_cancel_left]
  | minus =>
    have hp : ((-N a η + m:ℤ):ℝ) < 0 := by exact_mod_cast neg_offset hm
    rw [Side.sign,neg_one_mul,abs_of_neg hp,Int.cast_add,Int.cast_neg]
    rw [show -(-(N a η:ℝ)+m) - N a η = -(m:ℝ) by ring,abs_neg]

lemma exp_N (ha : a.Valid) {r : ℝ} (hr : 0 < r) (d : ℕ) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), Real.exp (-r*(N a η:ℝ)) ≤ η^d := by
  have hd := Real.sqrt_pos.mpr ha.D_pos
  have hc : Tendsto (fun η : ℝ => d*Real.sqrt a.D * η * (η*L η)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((eta_tendsto.const_mul (d*Real.sqrt a.D)).mul tendsto_eta_L)
  filter_upwards [eta_small,N_bound ha,hc.eventually (ge_mem_nhds (show (0:ℝ)<r/4 by positivity))]
    with η he hn h
  have hη := he.1
  have heq : η^d = Real.exp (-(d:ℝ) * L η) := by
    simp [L,Real.exp_nat_mul,Real.exp_log hη]
  rw [heq,Real.exp_le_exp]
  apply le_of_mul_le_mul_left _ (show 0 < Real.sqrt a.D*η^2 by positivity)
  nlinarith only [h, mul_le_mul_of_nonneg_left hn.1 hr.le]

def decay (r : ℝ) (j : ℤ) := Real.exp (-r*|(j:ℝ)|)

lemma decay_pos (r : ℝ) (j : ℤ) : 0 < decay r j := Real.exp_pos _
lemma decay_one (hr : 0 < η) (j : ℤ) : decay η j ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) (abs_nonneg _))
@[simp] lemma decay_zero (r : ℝ) : decay r 0 = 1 := by simp [decay]

lemma small_far {r : ℝ} {d : ℕ} (hr : 0 < r)
    (he : Real.exp (-r*(N a η:ℝ)) ≤ η^d) {w : ℝ}
    (h : (N a η:ℝ) + |(n:ℝ)| + |(m:ℝ)| ≤ 8*|w|) :
    Real.exp (-(8*r)*|w|) ≤ η^d * (decay r n * decay r m) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he
    (mul_nonneg (decay_pos _ _).le (decay_pos _ _).le))
  rw [decay,decay,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  nlinarith only [mul_le_mul_of_nonneg_left h hr.le]

end Initial
end DelayedHopf
