module

public import HopfSolutions.Proof.FactorFloor

/-! Conversion between the polynomial and logarithmic bounds and the weight at the minimum. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Factor

open Metric

variable {a : Data} {b : Setup} {η χ χ₀ B K M A s t r R v u x y ε δ : ℝ}
variable {z w c : ℂ} {f g G : ℂ → ℂ} {F : ℕ → ℂ → ℂ} {m n d : ℕ}
variable {e p : ℕ → ℝ} {U : ℕ → Trajectory} {u₀ : Trajectory}

def logCost (a : Data) (d : ℕ) (k K : ℝ) :=
  (|Real.log K| + |Real.log k| + (d:ℝ)/2)/a.p

lemma log_estimates (ha : a.Valid) (he : 0 < η) (hL : 1 ≤ L η) (hk : 0 < v)
    (hh : v*η^((d:ℝ)/2) ≤ u) (hu : u ≤ K) :
    -logCost a d v K ≤ -Real.log u/a.p ∧ -Real.log u/a.p ≤ logCost a d v K * L η ∧
    (v ≤ u → |-Real.log u/a.p| ≤ logCost a d v K) := by
  have hp := ha.p_pos
  have hd : 0 ≤ (d:ℝ)/2 := by positivity
  have hn : 0 < v*η^((d:ℝ)/2) := by positivity
  have h₁ := Real.log_le_log (hn.trans_le hh) hu
  have h₂ := Real.log_le_log hn hh
  rw [Real.log_mul hk.ne' (by positivity),Real.log_rpow he] at h₂
  have hm := le_trans h₁ (le_abs_self _)
  have hf : -logCost a d v K ≤ -Real.log u/a.p := by
    unfold logCost
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (by linarith [abs_nonneg (Real.log v)]) hp.le
  refine ⟨hf,?_,fun hb => abs_le.mpr ⟨hf,?_⟩⟩
  · rw [logCost,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hp.le
    have hg := le_mul_of_one_le_right (add_nonneg (abs_nonneg (Real.log K))
      (abs_nonneg (Real.log v))) hL
    rw [L_eq] at hg ⊢
    linarith [neg_le_abs (Real.log v),abs_nonneg (Real.log K)]
  unfold logCost
  exact div_le_div_of_nonneg_right (by
    linarith [Real.log_le_log hk hb,neg_le_abs (Real.log v),abs_nonneg (Real.log K)]) hp.le

lemma max_upper {j : Extraction} (ha : a.Valid) (he : 0 < η)
    (hm : IsLeast (times a η) (tStar a η)) (hq : Maximum a b η χ u₀ j)
    (hb : ∀ X ∈ sublevel a η b.g₀,
      ‖(signal a b η χ u₀ X).1‖ ≤ K ∧ ‖(signal a b η χ u₀ X).2‖ ≤ K) :
    qStar a b η χ u₀ j ≤ Real.exp b.Kstar*K := by
  obtain ⟨X,hX,heq⟩ := hq.1
  have hg := Clock.gap_nonneg hm ((Clock.sublevel_iff _ _ _ _).mp hX).1
  have hp := ha.p_pos
  have hh : Real.exp (-a.p * gap a η X / η) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le) hg) he.le)
  rw [← heq]
  apply le_trans (mul_le_of_le_one_left (by unfold amplitude; positivity) hh)
  cases j
  · exact mul_le_mul_of_nonneg_left (hb X hX).1 (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_left (hb X hX).2 (Real.exp_pos _).le

lemma max_lower {j : Extraction} (hg : 0 < b.g₀)
    (hm : IsLeast (times a η) (tStar a η)) (hq : Maximum a b η χ u₀ j)
    (hb : ∀ X ∈ sublevel a η b.g₀,
      v ≤ min ‖(signal a b η χ u₀ X).2‖ ‖(signal a b η χ u₀ X).1‖) :
    Real.exp b.Kstar*v ≤ qStar a b η χ u₀ j := by
  obtain ⟨x,_,hx,hh⟩ := minimum hm
  have hx' := Clock.sublevel_mono a η hg.le hx
  refine le_trans ?_ (hq.2 ⟨(x:Space),hx',rfl⟩)
  simp only [hh,mul_zero,zero_div,Real.exp_zero,one_mul,amplitude]
  cases j
  · exact mul_le_mul_of_nonneg_left (le_min_iff.mp (hb _ hx')).2 (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_left (le_min_iff.mp (hb _ hx')).1 (Real.exp_pos _).le

end Factor
end DelayedHopf
