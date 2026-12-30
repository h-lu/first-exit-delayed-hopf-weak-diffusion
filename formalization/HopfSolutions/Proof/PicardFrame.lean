module

public import HopfSolutions.Proof.PersistRadial

/-! Families of analytic patches in fast time, with a common small parameter. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Picard

open Metric Persist
variable {a : Data} {η χ s t r R x y v δ A B C D H K M P : ℝ}
variable {X : Space} {f g : ℂ → ℂ} {u : Trajectory} {z w : ℂ} {n m : ℕ}

structure Frame where
  η : ℝ
  small : η ∈ Ioc 0 1
  χ : ℝ
  s : ℝ
  X : Space
  f : ℂ → ℂ

abbrev Family := Frame → ℝ → ℂ → ℂ

def patch (d : Frame) (r : ℝ) := ball (0:ℂ) (r*(Persist.radius d.η))

lemma patch_iff {d : Frame} : z ∈ patch d r ↔ ‖z‖ < r*(Persist.radius d.η) := mem_ball_zero_iff

lemma patch_mono {d : Frame} (h : r ≤ R) : patch d r ⊆ patch d R :=
  ball_subset_ball (mul_le_mul_of_nonneg_right h (radius_pos d.small.1).le)

lemma patch_conj {d : Frame} (hz : z ∈ patch d r) : conj z ∈ patch d r := by
  simpa only [patch_iff,Complex.norm_conj] using hz

def scale (d : Frame) (n : ℕ) := (d.η ^ (1/8:ℝ))^n

lemma scale_pos (d n) : 0 < scale d n :=
  pow_pos (Real.rpow_pos_of_pos d.small.1 _) _

lemma scale_eq (d n) : scale d n = d.η ^ ((n:ℝ)/8) := by
  rw [scale,← Real.rpow_mul_natCast d.small.1.le,one_div,inv_mul_eq_div]

lemma scale_mono (d : Frame) (h : m ≤ n) : scale d n ≤ scale d m :=
  pow_le_pow_of_le_one (Real.rpow_nonneg d.small.1.le _)
    (Real.rpow_le_one d.small.1.le d.small.2 (by norm_num)) h

@[simp] lemma scale_zero (d : Frame) : scale d 0 = 1 := pow_zero _
lemma scale_le (d n) : scale d n ≤ 1 := (scale_mono d (Nat.zero_le n)).trans_eq (scale_zero d)
lemma scale_add (d m n) : scale d (m+n) = scale d m*scale d n := pow_add _ _ _

end Picard
end DelayedHopf
