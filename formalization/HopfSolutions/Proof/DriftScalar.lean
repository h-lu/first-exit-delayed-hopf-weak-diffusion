module

public import HopfSolutions.Proof.DriftEuler

/-! Only the eigenvalue three contributes a free linear term. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Drift

open Bromwich
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {x y v t s r α ν B C D L K : ℝ} {w b c z : ℂ} {n : ℤ}
variable {P Q R S : Spectrum} {f g : ℝ → ℂ} {F G : ℝ → E}

lemma mean_asymptotic (h : ContinuousOn f (Icc 0 1)) (hν : ν ≤ 3)
    (he : Err (res ν f)) :
    ∃ c : ℂ, Tendsto (ratio ν f) (𝓝[>] 0) (𝓝 c) ∧
      Err (fun x => mean f x - (Real.sqrt x)^(ν-1) • c) := by
  obtain ⟨c,hc,B,hB,hc'⟩ := ratio_limit h hν he
  refine ⟨c,hc,B,hB,?_⟩
  have hl : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,small.mono fun x hx => Real.sqrt_pos.2 hx.1⟩
    simpa using (Real.continuous_sqrt.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [small,hl.eventually hc'] with x hx hh
  let y := Real.sqrt x
  have hy : 0 < y := Real.sqrt_pos.2 hx.1
  have hx' : y^2 = x := Real.sq_sqrt hx.1.le
  have hd : y^(ν-1) • ratio ν f y = mean f x := by
    rw [ratio_eq hy,smul_smul,← Real.rpow_add hy,show ν-1+(1-ν)=0 by ring,
      Real.rpow_zero,one_smul,hx']
  change ‖mean f x-y^(ν-1) • c‖ ≤ _
  have hp := Real.rpow_nonneg hy.le (ν-1)
  rw [← hd,← smul_sub,norm_smul,Real.norm_of_nonneg hp]
  refine (mul_le_mul_of_nonneg_left hh hp).trans_eq ?_
  change y^(ν-1)*(B*y^(7/2-ν+1)) = B*Arc.pow7 x
  rw [mul_left_comm,← Real.rpow_add hy,show ν-1+(7/2-ν+1)=7/2 by ring,← pow_sq hy,hx']

lemma scalar_stable (h : ContinuousOn f (Icc 0 1)) (h₀ : f 0 = 0)
    (hν : ν ≤ 1) (he : Err (res ν f)) : Err f := by
  obtain ⟨c,hc,ht⟩ := mean_asymptotic h (by linarith : ν ≤ 3) he
  have hz := tendsto_nhds_unique hc (ratio_zero h h₀ hν)
  simp only [hz,smul_zero,sub_zero] at ht
  exact (he.add (ht.mul ν)).congr (Eventually.of_forall fun x => sub_add_cancel ..)

lemma scalar_free (h : ContinuousOn f (Icc 0 1)) (he : Err (res 3 f)) :
    ∃ c : ℂ, Err (fun x => f x-c*x) := by
  obtain ⟨c,_,ht⟩ := mean_asymptotic h le_rfl he
  refine ⟨3*c,(he.add (ht.mul 3)).congr ?_⟩
  filter_upwards [small] with x hx
  rw [show (3:ℝ)-1=(2:ℕ) by norm_num,Real.rpow_natCast,Real.sq_sqrt hx.1.le,
    Complex.real_smul,res]
  push_cast
  ring

end Drift
end DelayedHopf
