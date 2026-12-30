module

public import HopfSolutions.Proof.FastParity

/-! Backward integration at a positive real rate, without a factor of the terminal time. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Fast

open Tracks Passage Spectral
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ x y s t T A M D : ℝ}
variable {z c : ℂ} {I : Set ℝ} {i : Channel} {X : Space} {m d : ℕ} {n : ℤ}
variable {J P Q : Jet} {U V W : ℝ → Jet} {p q : ℤ → ℝ}
variable {F : System}

variable {f g : ℝ → ℕ → ℂ} {w : ℕ → ℂ}

lemma backward_pay (hk : 0 < K) (hA : 0 ≤ A) (t T : ℝ) :
    (∫ s in t..T, Real.exp (K*(t-s)) * A) ≤ A/K := by
  let G (s : ℝ) := -(A/K) * Real.exp (K*(t-s))
  have hd (s : ℝ) : HasDerivAt G (Real.exp (K*(t-s))*A) s := by
    convert ((((hasDerivAt_id' s).const_sub t).const_mul K).exp).const_mul (-(A/K)) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [G,sub_self,mul_zero,Real.exp_zero,mul_one,sub_neg_eq_add]
  exact add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg (by simp [div_nonneg hA hk.le])
    (Real.exp_pos _).le)

lemma backward_drive (hr : 0 ≤ r) (hz : z.re = -K) (hk : 0 < K)
    (ht : t ≤ T) (hc : ∀ d, ContinuousOn (fun s => f s d) (Icc t T))
    (hb : ∀ s ∈ Icc t T, pnorm m r (f s) ≤ A) :
    pnorm m r (fun d => ∫ s in T..t, Tracks.kernel z t s * f s d) ≤ A/K := by
  have ha := (pnorm_nn hr _ _).trans (hb t (left_mem_Icc.mpr ht))
  let F₀ := fun s => Tracks.kernel z t s • f s
  have hf (d) : ContinuousOn (fun s => F₀ s d) (Icc t T) :=
    ContinuousOn.mul (by unfold Tracks.kernel; fun_prop) (hc d)
  have he : pnorm m r (fun d => ∫ s in T..t, Tracks.kernel z t s * f s d) =
      pnorm m r (fun d => ∫ s in t..T, F₀ s d) := by
    simp only [pnorm,F₀,Pi.smul_apply,smul_eq_mul]
    simp_rw [intervalIntegral.integral_symm T t,norm_neg]
  rw [he]
  apply (pnorm_int hf ht hr m).trans
  apply le_trans _ (backward_pay hk ha t T)
  have hi : IntervalIntegrable (fun s => pnorm m r (F₀ s)) volume t T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact pnorm_cont _ continuousOn_const fun d _ => hf d
  refine intervalIntegral.integral_mono_on_of_le_Ioo ht hi
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs => ?_
  simp only [F₀,pnorm_scale,Tracks.kernel_norm,hz,neg_neg]
  exact mul_le_mul_of_nonneg_left (hb _ (Ioo_subset_Icc_self hs)) (Real.exp_pos _).le

lemma backward_solve (hr : 0 ≤ r) (hz : z.re = -K) (hk : 0 < K)
    (ht : t ≤ T) (hc : ∀ d, ContinuousOn (fun s => f s d) (Icc t T))
    (hb : ∀ s ∈ Icc t T, pnorm m r (f s) ≤ A) (w : ℕ → ℂ) :
    pnorm m r (fun d => solve z (w d) (fun s => f s d) T t) ≤
      Real.exp (K*(t-T))*pnorm m r w + A/K := by
  apply (pnorm_add hr m (Tracks.kernel z t T • w)
    (fun d => ∫ s in T..t, Tracks.kernel z t s * f s d)).trans
  rw [pnorm_scale,Tracks.kernel_norm,hz,neg_neg]
  exact add_le_add le_rfl (backward_drive hr hz hk ht hc hb)


lemma backward_error (hr : 0 ≤ r) (hz : z.re = -K) (hk : 0 < K)
    (hT : 0 ≤ T) (hc : ∀ d, ContinuousOn (fun s => f s d) (Icc 0 T))
    (hb : ∀ s ∈ Icc 0 T, pnorm m r (f s) ≤ A)
    (hd : ∀ d, d ≤ m → ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun t => g t d)
      (-z * g s d + f s d) (Icc 0 T) s) :
    pnorm m r (g 0) ≤ Real.exp (-K*T)*pnorm m r (g T) + A/K := by
  have he (d) (h : d ≤ m) := solve_eq (hc d) (right_mem_Icc.mpr hT)
    (g := fun s => g s d) (hd d h) (left_mem_Icc.mpr hT)
  have hu := backward_solve hr hz hk hT hc hb (g T)
  rw [zero_sub,mul_neg,← neg_mul] at hu
  apply le_trans _ hu
  exact pnorm_le hr fun d h => (congrArg norm (he d h)).le

lemma symbol_re_zero (a : Data) (η : ℝ) (i) : (symbol a η i 0).re = -a.p := by
  cases i <;> simp [symbol_zero,Channel.coeff,Data.Λ]

lemma cost_single (hr : 0 ≤ r) (hP : ∀ i, pnorm m r (P i 0) ≤ A)
    (hz : ∀ i n d, n ≠ 0 → P i n d = 0) : Control m r freq P A := by
  intro i S
  have he (n : ℤ) (hn : n ≠ 0) :
      freq n * pnorm m r (fun d => line P i d n) = 0 := by
    simp [pnorm,line,fun d => hz i n d hn]
  by_cases hn : (0:ℤ) ∈ S
  · rw [Finset.sum_eq_single_of_mem 0 hn (fun n _ h => he n h)]
    simpa only [freq,Int.cast_zero,abs_zero,add_zero,one_mul,line] using hP i
  rw [Finset.sum_eq_zero (fun n h => he n (ne_of_mem_of_not_mem h hn))]
  exact (pnorm_nn hr _ _).trans (hP i)

end Fast
end DelayedHopf
