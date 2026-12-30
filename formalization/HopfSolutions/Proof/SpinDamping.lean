module

public import HopfSolutions.Proof.SpinForcing

/-! Absorption of the spatial and angular losses for all nonzero frequencies. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Spin

open Tracks Spectral Passage Growth
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X : Space} {u : Trajectory} {i : Channel} {j n : ℤ} {d m : ℕ} {S : Finset ℤ}
variable {P Q J W : Jet} {U V : ℝ → Jet} {I : Set ℝ} {f g : ℕ → ℂ}

open Fast Band
variable {T₁ ε δ H L₀ A₀ B₀ K₀ : ℝ} {ζ : ℂ} {F : Fast.System}
variable {Y Z : ℝ → Jet} {q : ℝ → ℂ}
variable {α β₀ γ e d₀ d₁ v₀ : ℝ} {ξ ζ₀ z₀ z₁ c₀ c₁ : ℂ}
variable {V₀ : Variations} {I₀ : Set ℝ} {S₀ : Finset ℤ}

def Margin (a : Data) (η χ c : ℝ) :=
  4*cond a * (heatCost₀ a η + 2*|χ| + c) ≤ a.p/2

def rise (a : Data) (w c : ℝ) := 4*cond a*(5*|a.p-w| + 2*c)
def decay (a : Data) (n : ℤ) := if n = 0 then 0 else -a.p*(1+square n)

lemma freq_le (n) : freq n ≤ 2 + square n := by
  unfold freq square
  nlinarith only [sq_nonneg (|(n:ℝ)|-1),sq_abs (n:ℝ),sq_nonneg (n:ℝ)]

lemma decay_eigen (ha : a.Valid) (i n) : (eigen a i n).re ≤ decay a n := by
  by_cases hn : n = 0
  · subst n
    simpa [decay] using eigen_zero ha i
  simpa [decay,hn] using (eigen_re hn a i).le

lemma damping (ha : a.Valid) (h : Margin a η χ c) (hg : 0 ≤ c)
    (w) (hn : n ≠ 0) :
    decay a n + surcharge a η χ w c n ≤ -3*a.p/2 + rise a w c := by
  have hu := square_one hn
  have hl := mul_le_mul_of_nonneg_right h (square_nn n)
  have hc := mul_le_mul_of_nonneg_left (freq_le n) hg
  have he : 2*|χ| ≤ 2*|χ| * square n := le_mul_of_one_le_right (by positivity) hu
  have he' : fee a η χ w n + c * freq n ≤
      (heatCost₀ a η + 2*|χ| + c)*square n + (5*|a.p-w| + 2*c) := by
    rw [fee,phaseCost,ite_eq_right hn]
    linarith only [hc,he]
  unfold decay surcharge rise
  rw [ite_eq_right hn]
  linarith only [mul_le_mul_of_nonneg_left he' (mul_nonneg (by norm_num : (0:ℝ) ≤ 4)
    (cond_pos ha).le),hl,le_mul_of_one_le_right ha.p_pos.le hu]

lemma damping_all (ha : a.Valid) (h : Margin a η χ c) (hg : 0 ≤ c)
    (w n) : decay a n + surcharge a η χ w c n ≤ rise a w c := by
  by_cases hn : n = 0
  · subst n
    simp only [decay,ite_true,surcharge,fee,square,Int.cast_zero,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,mul_zero,zero_add,phaseCost,freq,abs_zero,add_zero,mul_one,rise]
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by norm_num) (cond_pos ha).le)
  linarith only [damping ha h hg w hn,ha.p_pos]

end Spin
end DelayedHopf
