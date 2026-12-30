module

public import HopfSolutions.Proof.ScaledBands
public import Mathlib.RingTheory.PowerSeries.Basic

/-! The polynomial norm is submultiplicative. Algebraic identities use Mathlib's formal power series ring. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Scaled

open Passage Tracks Growth Spectral Carrier

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ R₀ x y w Y : ℝ}
variable {t z : ℂ} {i : Channel} {j : Side} {p : Patch} {F₀ : Frame}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad}
variable {m d : ℕ} {n l : ℤ} {q : Bool} {J U V : Jet} {f g : Field.Series} {P Q : Field.Packet}

open Taylor

def series (f : Field.Series) := PowerSeries.mk f
lemma series_inj : Function.Injective series := by
  intro U V h
  funext n
  simpa only [series,PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff n) h

lemma series_times (f g : Field.Series) : series (Rebuild.times f g) = series f * series g := by
  apply PowerSeries.ext
  intro d
  simp only [series,PowerSeries.coeff_mul,PowerSeries.coeff_mk,Rebuild.times]
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => f j*g k) d).symm

lemma series_plus (f g : Field.Series) : series (f+g) = series f + series g :=
  PowerSeries.ext fun d => by simp [series]

lemma series_minus (f g : Field.Series) : series (f-g) = series f - series g :=
  PowerSeries.ext fun d => by simp [series]

lemma series_zero : series 0 = 0 := PowerSeries.ext fun d => by simp [series]

lemma series_const (z : ℂ) : series (flat z) = PowerSeries.C z :=
  PowerSeries.ext fun d => by simp [series,PowerSeries.coeff_C,flat]

lemma series_scale (z : ℂ) (f : Field.Series) : series (z • f) = PowerSeries.C z * series f :=
  PowerSeries.ext fun d => by simp [series,PowerSeries.coeff_C_mul]

lemma times_comm (f g : Field.Series) : Rebuild.times f g = Rebuild.times g f :=
  series_inj (by simp only [series_times,mul_comm])

lemma times_assoc (f g h : Field.Series) : Rebuild.times (Rebuild.times f g) h = Rebuild.times f (Rebuild.times g h) :=
  series_inj (by simp only [series_times,mul_assoc])

lemma times_le (hr : 0 ≤ r) (m : ℕ) (f g : Field.Series) :
    pnorm m r (Rebuild.times f g) ≤ pnorm m r f * pnorm m r g := by
  let u n := ‖f n‖*r^n
  let w n := ‖g n‖*r^n
  calc
    _ ≤ ∑ d ∈ Finset.range (m+1), ∑ j ∈ Finset.range (d+1), u j * w (d-j) := by
      refine Finset.sum_le_sum fun d _ =>
        (mul_le_mul_of_nonneg_right (norm_sum_le ..) (pow_nonneg hr d)).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => le_of_eq ?_
      dsimp only [u,w]
      rw [norm_mul,mul_mul_mul_comm ‖f j‖,← pow_add,Nat.add_sub_of_le
        (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    _ ≤ _ := by
      rw [Finset.sum_range_diag_flip _ (fun i j => u i*w j),pnorm,pnorm,Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le ..))
        (fun _ _ _ => by positivity)

lemma pnorm_zero (m : ℕ) (r : ℝ) : pnorm m r 0 = 0 := by simp [pnorm]

lemma pnorm_diff (hr : 0 ≤ r) (m : ℕ) (f g : Field.Series) :
    pnorm m r (f-g) ≤ pnorm m r f + pnorm m r g := by
  unfold pnorm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun d _ => by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (norm_sub_le ..) (pow_nonneg hr d)

lemma pnorm_symm (m : ℕ) (r : ℝ) (f g : Field.Series) :
    pnorm m r (f-g) = pnorm m r (g-f) := by
  exact Finset.sum_congr rfl fun d _ => congrArg (· * r^d) (norm_sub_rev (f d) (g d))

lemma pnorm_of (hr : 0 ≤ r) (hf : pnorm m r (f-g) ≤ B) (hg : pnorm m r g ≤ C) :
    pnorm m r f ≤ B+C := by
  simpa only [sub_add_cancel] using (pnorm_add hr m (f-g) g).trans (add_le_add hf hg)

end Scaled
end DelayedHopf
