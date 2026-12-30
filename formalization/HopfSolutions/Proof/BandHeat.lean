module

public import HopfSolutions.Proof.BandSupport

/-! High angular dissipation absorbs the first spatial derivative in the growth interval. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Band

open Tracks Spectral Passage Growth
variable {a : Data} {b : Setup} {η χ χ₀ c h k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X : Space} {u : Trajectory} {i : Channel} {j n : ℤ} {d m : ℕ} {S : Finset ℤ}
variable {P Q J W : Jet} {U V : ℝ → Jet} {I : Set ℝ} {f g : ℕ → ℂ}

open Fast
variable {F : Fast.System}

lemma absorb_heat (hh : Heat F.heat K) (hc : 0 ≤ c) (hk : K*c ≤ 1)
    (i) (hn : n ≠ 0) : (-F.heat i n).re + c*freq n ≤ 2*c := by
  rw [Complex.neg_re]
  by_cases hs : freq n ≤ 2
  · linarith only [hh.stable i n hn,mul_le_mul_of_nonneg_left hs hc]
  have h := hh.gap i n (lt_of_not_ge hs)
  have hK := zero_lt_one.trans_le hh.one
  have hv := mul_le_mul_of_nonneg_right hk (freq_pos n).le
  have hl : c*freq n ≤ (F.heat i n).re := by
    apply le_of_mul_le_mul_left _ hK
    linarith only [h,hv,show freq n ≤ freq n^2 by nlinarith only [freq_one n]]
  linarith

lemma forward_heat (hh : Heat (actual a b η χ X).heat K)
    (hp : 0 ≤ a.p) (hc : 0 ≤ c) (hk : K*c ≤ 1) (i n) :
    (-(actual a b η χ X).heat i n).re+c*freq n ≤ a.p+2*c := by
  by_cases hn : n = 0
  · simp only [hn,actual,coefficients,symbol_zero,neg_neg,freq,Int.cast_zero,abs_zero,add_zero,mul_one]
    cases i <;> simp [Channel.coeff,Data.Λ] <;> linarith
  exact (absorb_heat hh hc hk i hn).trans (le_add_of_nonneg_left hp)

def Driven (F : Fast.System) (S : Finset ℤ) (m : ℕ) (I : Set ℝ) (t : ℝ)
    (U : ℝ → Jet) (J : Jet) :=
  Forced S m I t U (fun i n => -F.heat i n) (F.lin t (U t) + J)

lemma driven (h : Conditions F m r T K c M D) (ht : t ∈ I) (ht' : t ∈ Icc 0 T)
    (hd : Driven F S m I t U J) (hs : Short m (U t))
    (ha : ∀ i n, n ∈ S → (-F.heat i n).re+c*freq n ≤ A) :
    Support (fun s => total S m r (U s)) I t
      (A*total S m r (U t) + total S m r J) := by
  apply support_simple h.radius ht hd
  intro i n hn
  apply (add_le_add le_rfl (pnorm_add h.radius.le m (F.lin t (U t) i n) (J i n))).trans
  linarith only [Shift.lin_mode h.radius hs (h.cost _ ht' i n),
    mul_le_mul_of_nonneg_right (ha i n hn) (pnorm_nn h.radius.le m (U t i n))]

lemma react (h : Conditions F m r T K c M D) (P S) :
    total S m r (F.react P) ≤ M*total S m r P := by
  rw [total,total,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  have hv (i) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (h.factor i) (pnorm_nn h.radius.le m (P i n))) (freq_pos n).le
  simp only [jet_eq,Fast.System.react,pnorm_scale]
  linarith only [hv .direct,hv .reflected]

end Band
end DelayedHopf
