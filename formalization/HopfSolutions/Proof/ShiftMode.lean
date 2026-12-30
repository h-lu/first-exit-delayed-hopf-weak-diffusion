module

public import HopfSolutions.Proof.ShiftRapid

/-! Fixed-radius mode estimates for a mixed initial and terminal value problem. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Shift

open Tracks Spectral Passage Growth Dependence Recenter
variable {a : Data} {b : Setup} {η χ χ₀ δ γ ε A B C D K M L H R r s t x y k : ℝ}
variable {ξ z w c : ℂ} {m d j : ℕ} {i : Channel} {n : ℤ} {X : Space} {F : Frame}
variable {P Q J V : Jet} {U W : ℂ → Jet} {I : Set ℝ} {S : Set ℂ} {G : Trace}
variable {p q l : ℕ → ℤ → ℂ} {f g : ℕ → ℂ}

variable {Y Z : ℝ → Jet} {T : ℝ} {π₀ : Channel → ℤ → ℂ}

open Fast
variable {G₁ : Fast.System} {k₁ : ℕ}

structure Solution (G₁ : Fast.System) (m : ℕ) (r T K C M H A : ℝ)
    (P : Jet) (Y : ℝ → Jet) : Prop extends Conditions G₁ m r T K C M H where
  path : Fast.Path (Icc 0 T) m r A Y
  solves : G₁.Solves m T P Y

lemma solution (h : Small G₁ m r T K C M H A P) :
    Solution G₁ m r T K C M H A P (G₁.solution m T P) :=
  ⟨h.toConditions,h.path,h.solves⟩

def volumeCost (m : ℕ) (r : ℝ) := ∑ d ∈ Finset.range (m+1), r^d

lemma volume_nn (m : ℕ) (hr : 0 ≤ r) : 0 ≤ volumeCost m r :=
  Finset.sum_nonneg fun _ _ => pow_nonneg hr _

lemma weighted_norm (hr : 0 ≤ r) (hh : ∀ d, d ≤ m → A*‖f d‖ ≤ B) :
    A*pnorm m r f ≤ B*volumeCost m r := by
  rw [pnorm,volumeCost,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d hd
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hh d (Nat.le_of_lt_succ (Finset.mem_range.mp hd)))
    (pow_nonneg hr _)

lemma gain_norm (hr : 0 ≤ r) (hp : Gain k₁ P A) (m : ℕ) (i n) :
    freq n^k₁*pnorm m r (P i n) ≤ (A*volumeCost m r)*Cells.sqTail n :=
  (weighted_norm hr (fun d _ => hp i n d)).trans_eq (by ring)

lemma point_bound (hr : 0 < r) (hd : d ≤ m)
    (h : A*pnorm m r f ≤ B) (ha : 0 ≤ A) :
    A*‖f d‖ ≤ B/floorWeight r m := by
  rw [le_div_iff₀ (floor_pos hr _),mul_assoc]
  exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (Section.floor_le hr hd)
    (norm_nonneg _)).trans (pnorm_point hr.le hd _)) ha).trans h

lemma lin_mode (hr : 0 < r) (hp : Short m P)
    (hf : ‖G₁.shift t i n‖ + loss m r (G₁.first i n) (G₁.second i n)/r*m ≤ C*freq n) :
    pnorm m r (G₁.lin t P i n) ≤ C*freq n*pnorm m r (P i n) := by
  rw [Fast.System.lin]
  apply (pnorm_add hr.le _ _ _).trans
  rw [pnorm_scale]
  apply le_trans _ (mul_le_mul_of_nonneg_right hf (pnorm_nn hr.le _ _))
  rw [add_mul,mul_assoc (_/r)]
  exact add_le_add le_rfl ((spatial_le (hp i n) hr _ _).trans
    (mul_le_mul_of_nonneg_left (moment_le hr.le _ _) (div_nonneg (loss_nn hr _ _ _) hr.le)))

lemma fixed_support (hr : 0 < r) (ht : t ∈ I) {u : ℝ → ℕ → ℂ}
    (hd : ∀ d, d ≤ m → HasDerivWithinAt (fun s => u s d) (z*u t d+f d) I t) :
    Support (fun s => pnorm m r (u s)) I t (z.re*pnorm m r (u t)+pnorm m r f) := by
  simpa only [zero_div,zero_mul,add_zero] using
    pnorm_support ht (fun _ _ => hr) (hasDerivWithinAt_const _ _ _) hd

end Shift
end DelayedHopf
