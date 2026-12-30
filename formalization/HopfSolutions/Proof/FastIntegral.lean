module

public import HopfSolutions.Proof.FastHeat

/-! Integrating finite Taylor and angular sums against a common heat majorant. -/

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

variable {q₀ : Channel → ℤ → ℂ} {S : Finset ℤ}

def Coherent (I : Set ℝ) (U : ℝ → Jet) :=
  ∀ i n d, ContinuousOn (fun t => U t i n d) I

def start (T : ℝ) (n : ℤ) := if n = 0 then T else 0

lemma start_mem (hT : 0 ≤ T) (n : ℤ) : start T n ∈ Icc 0 T := by
  unfold start
  split <;> simp [hT]

def response (T : ℝ) (q₀ : Channel → ℤ → ℂ) (U : ℝ → Jet) (t : ℝ) : Jet :=
  fun i n d => ∫ s in start T n..t, Tracks.kernel (q₀ i n) t s * U s i n d

lemma pnorm_int {f : ℝ → ℕ → ℂ} (hf : ∀ d, ContinuousOn (fun s => f s d) (Icc x y))
    (h : x ≤ y) (hr : 0 ≤ r) (m : ℕ) :
    pnorm m r (fun d => ∫ s in x..y, f s d) ≤ ∫ s in x..y, pnorm m r (f s) := by
  have hi (d : ℕ) : IntervalIntegrable (fun s => ‖f s d‖ * r^d) volume x y := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h]
    exact (hf d).norm.mul continuousOn_const
  unfold pnorm
  rw [intervalIntegral.integral_finsetSum (fun d _ => hi d)]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [intervalIntegral.integral_mul_const]
  exact mul_le_mul_of_nonneg_right (intervalIntegral.norm_integral_le_integral_norm h)
    (pow_nonneg hr d)

def envelope (q₀ : Channel → ℤ → ℂ) (U : ℝ → Jet) (m : ℕ) (r t : ℝ) (i : Channel)
    (n : ℤ) (s : ℝ) :=
  freq n * (‖Tracks.kernel (q₀ i n) t s‖ * pnorm m r (U s i n))

lemma response_mode (hc : Coherent (Icc x y) U) (h : x ≤ y)
    (he : (start T n = x ∧ t = y) ∨ (start T n = y ∧ t = x)) (hr : 0 ≤ r) (i m q₀) :
    freq n * pnorm m r (response T q₀ U t i n) ≤
      ∫ s in x..y, envelope q₀ U m r t i n s := by
  let f (s : ℝ) := Tracks.kernel (q₀ i n) t s • U s i n
  have h₁ (d) : ContinuousOn (fun s => f s d) (Icc x y) :=
    ContinuousOn.mul (by unfold Tracks.kernel; fun_prop) (hc i n d)
  have h₂ : pnorm m r (response T q₀ U t i n) = pnorm m r (fun d => ∫ s in x..y, f s d) := by
    rcases he with ⟨hx,ht⟩|⟨hx,ht⟩
    · simp only [pnorm,response,hx,ht,f,Pi.smul_apply,smul_eq_mul]
    simp only [pnorm,response,hx,ht,f,Pi.smul_apply,smul_eq_mul]
    simp_rw [intervalIntegral.integral_symm y x,norm_neg]
  rw [h₂]
  apply (mul_le_mul_of_nonneg_left (pnorm_int h₁ h hr m) (freq_pos _).le).trans_eq
  simp only [f,pnorm_scale,envelope,intervalIntegral.integral_const_mul]


lemma response_sum {g : ℝ → ℝ} (hc : Coherent (Icc x y) U) (h : x ≤ y)
    (he : ∀ n ∈ S, (start T n = x ∧ t = y) ∨ (start T n = y ∧ t = x))
    (hr : 0 ≤ r) (hi : IntervalIntegrable g volume x y)
    (hm : ∀ s ∈ Ioo x y, ∑ n ∈ S, envelope q₀ U m r t i n s ≤ g s) :
    (∑ n ∈ S, freq n * pnorm m r (response T q₀ U t i n)) ≤ ∫ s in x..y, g s := by
  have h₁ (n) : ContinuousOn (envelope q₀ U m r t i n) (Icc x y) :=
    continuousOn_const.mul (ContinuousOn.mul (by unfold Tracks.kernel; fun_prop)
      (pnorm_cont m continuousOn_const fun d _ => hc i n d))
  have h₂ (n) : IntervalIntegrable (envelope q₀ U m r t i n) volume x y := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h]
    exact h₁ n
  apply (Finset.sum_le_sum (fun n hn => response_mode hc h (he n hn) hr i m q₀)).trans
  rw [← intervalIntegral.integral_finsetSum (fun n _ => h₂ n)]
  refine intervalIntegral.integral_mono_on_of_le_Ioo h ?_ hi hm
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le h]
  exact continuousOn_finsetSum _ (fun n _ => h₁ n)

lemma Coherent.mono {I' : Set ℝ} (hc : Coherent I U) (h : I' ⊆ I) : Coherent I' U :=
  fun i n d => (hc i n d).mono h

lemma envelope_sum (hr : 0 ≤ r) (hb : Control m r (fun _ => 1) (U s) A)
    (hM : 0 ≤ M) (he : ∀ n ∈ S, freq n * ‖Tracks.kernel (q₀ i n) t s‖ ≤ M) :
    ∑ n ∈ S, envelope q₀ U m r t i n s ≤ M*A := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (hb i S) hM)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  rw [envelope,← mul_assoc,one_mul]
  exact mul_le_mul_of_nonneg_right (he n hn) (pnorm_nn hr _ _)

end Fast
end DelayedHopf
