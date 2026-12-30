module

public import HopfSolutions.Proof.ArcWeighted

/-! The odd uniqueness estimate uses only the parity and normalizations of the frozen system. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


variable {w b : ℂ} {i : Side} {A B C E : Spectrum} {K D : ℝ} {x : ℝ} {n : ℤ}

structure Candidate (w : ℂ) (i : Side) (A C : Spectrum) : Prop where
  cont : ContinuousOn A (Icc 0 1)
  cont' : ContinuousOn C (Icc 0 1)
  parity : ∀ x ∈ Icc (0:ℝ) 1, Kind 1 (A x)
  start : OddOrigin w (channel w i) A
  eqn : ∀ x ∈ Ioc (0:ℝ) 1, ∀ n : ℤ, Odd n →
    A x n = channel w i*x/(3*(channel w i*x-symbol n)) * triple A C x n

lemma candidates (h : OddSystem w A C) : Candidate w .plus A C ∧ Candidate w .minus C A := by
  obtain ⟨ha,hc,ha₀,hc₀,hp,he⟩ := h
  refine ⟨⟨ha,hc,fun x hx n hn => (hp x hx n (Int.even_iff.mpr (by omega))).1,
    ha₀,fun x hx n hn => ?_⟩,⟨hc,ha,fun x hx n hn =>
      (hp x hx n (Int.even_iff.mpr (by omega))).2,hc₀,fun x hx n hn => (he x hx n hn).2⟩⟩
  simpa only [channel,one_mul] using (he x hx n hn).1

lemma odd_mult_norm (hb : ‖b‖ = 1) (hx : x ∈ Ioc (0:ℝ) 1) (hn : Odd n) :
    ‖b*x/(3*(b*x-symbol n))‖ ≤ 1/3 := by
  have he : x ≤ ‖b*x-symbol n‖ := by
    rcases odd_cases hn with h|h
    · rw [symbol_one h,sub_zero,unit_mul hb hx.1.le]
    exact hx.2.trans ((by norm_num : (1:ℝ) ≤ 7).trans (symbol_gap hb ⟨hx.1.le,hx.2⟩ h))
  rw [norm_div,norm_mul (3:ℂ),Complex.norm_ofNat,unit_mul hb hx.1.le,
    div_le_iff₀ (mul_pos (by norm_num) (hx.1.trans_le he))]
  linarith only [he]

lemma Candidate.lip (h : Candidate w i A C) (k : Candidate w i B E)
    (hw : ‖w‖ = 1) (hx : x ∈ Ioc (0:ℝ) 1) :
    ‖A x-B x‖ ≤ 1/3 * ‖average3 A A C x-average3 B B E x‖ := by
  have ht : x ∈ Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
  apply norm_le_of_sum ((mass _).mul_left (1/3))
  intro n
  rw [sub_apply]
  rcases Int.even_or_odd n with hn|hn
  · rw [h.parity x ht n (by have := Int.even_iff.mp hn; omega),
      k.parity x ht n (by have := Int.even_iff.mp hn; omega),sub_zero,norm_zero]
    positivity
  rw [sub_apply,triple_eq h.cont h.cont' ht,triple_eq k.cont k.cont' ht,
    h.eqn x hx n hn,k.eqn x hx n hn,← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_right (odd_mult_norm (unit_channel hw i) hx hn) (norm_nonneg _)

lemma Candidate.zero (h : Candidate w i A C) : A 0 = e := origin_value h.start

lemma Candidate.growth (h : Candidate w i A C) : ∃ K ≥ 0, Growth K A :=
  growth_of_origin h.zero h.cont

lemma Candidate.near (h : Candidate w i A C) (k : Candidate w i B E)
    (hK : 0 ≤ K) : ∃ D ≥ 0, Near K D A B := by
  obtain ⟨a,ha,h₁⟩ := power_bound h.start h.parity h.cont
  obtain ⟨b,hb,h₂⟩ := power_bound k.start k.parity k.cont
  refine ⟨a+b,by positivity,fun x hx => ?_⟩
  have h₃ := h₂ x hx
  rw [norm_sub_rev] at h₃
  apply (norm_sub_le_norm_sub_add_norm_sub _ (origin w i x) _).trans
  apply (add_le_add (h₁ x hx) h₃).trans
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_left (pow7_le hK hx.1) (by positivity)

lemma Candidate.improve (h : Candidate w i A C) (k : Candidate w i B E)
    (hw : ‖w‖ = 1) (ha : Growth K A) (hb : Growth K B) (hc : Growth K C)
    (h₁ : Near K D A B) (h₂ : Near K D C E) :
    Near K (0.98*D) A B := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl|hx'
  · simp [h.zero,k.zero,weight,pow7,Real.zero_rpow (by norm_num : (7/4:ℝ) ≠ 0)]
  exact (h.lip k hw ⟨hx',hx.2⟩).trans ((mul_le_mul_of_nonneg_left
    (averaged_est ha hb hc h₁ h₂ h.cont k.cont h.cont' k.cont' hx)
    (by norm_num : (0:ℝ) ≤ 1/3)).trans_eq (by ring))

end Arc
end DelayedHopf
