module

public import HopfSolutions.Proof.TrackClass
public import HopfSolutions.Proof.HeatClip

/-! Radial clipping at a summable envelope. Only used for construction at fixed sweep rate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Tracks

open Passage Cells

variable {i : Channel} {n : ℤ} {d m : ℕ} {u w : Jet} {U V : ℂ → Jet} {S : Set ℂ}

variable {M D : ℝ} {z t : ℂ}

def cap (M : ℝ) (z : ℂ) := (M / max M ‖z‖) • z

lemma const_norm (z : ℂ) : ‖ContinuousMap.const Space z‖ = ‖z‖ :=
  le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr (fun _ => le_rfl))
    ((ContinuousMap.const Space z).norm_coe_le_norm 0)

lemma embed_cap (M : ℝ) (z : ℂ) :
    Heat.clip M (ContinuousMap.const Space z) = ContinuousMap.const Space (cap M z) := by
  ext
  simp [Heat.clip,Heat.factor,cap,const_norm]

lemma cap_bound (hM : 0 < M) (z : ℂ) : ‖cap M z‖ ≤ M := by
  simpa only [embed_cap,const_norm] using Heat.clip_norm hM (ContinuousMap.const Space z)

lemma cap_fix (hM : 0 < M) (hz : ‖z‖ ≤ M) : cap M z = z := by
  rw [cap,max_eq_left hz,div_self hM.ne',one_smul]

lemma cap_norm (hM : 0 < M) (z : ℂ) : ‖cap M z‖ ≤ ‖z‖ := by
  rcases le_total ‖z‖ M with h|h
  · rw [cap_fix hM h]
  exact (cap_bound hM z).trans h

lemma cap_diff (hM : 0 < M) (z t : ℂ) : ‖cap M z - cap M t‖ ≤ 2*‖z-t‖ := by
  have he (z t : ℂ) : ContinuousMap.const Space z - ContinuousMap.const Space t =
      ContinuousMap.const Space (z-t) := rfl
  simpa only [embed_cap,he,const_norm] using
    Heat.clip_diff hM (ContinuousMap.const Space z) (ContinuousMap.const Space t)

lemma cap_cont (hM : 0 < M) : Continuous (cap M) := by
  have ht (z : ℂ) : max M ‖z‖ ≠ 0 := (hM.trans_le (le_max_left ..)).ne'
  unfold cap
  fun_prop

def cut (M : ℝ) (u : Jet) : Jet := fun i n d => cap (M*sqTail n) (u i n d)

lemma cut_bound (hM : 0 < M) (u : Jet) : Bound (cut M u) M :=
  fun _ n _ => cap_bound (mul_pos hM (sqTail_pos n)) _

lemma cut_fix (hM : 0 < M) (hu : Bound u M) : cut M u = u := by
  funext i n d
  exact cap_fix (mul_pos hM (sqTail_pos n)) (hu i n d)

lemma cut_zero (hM : 0 < M) : cut M 0 = 0 := cut_fix hM (zero_bound.mono hM.le)

lemma cut_diff (hM : 0 < M) (he : Bound (u-w) D) :
    Bound (cut M u - cut M w) (2*D) := by
  intro i n d
  rw [mul_assoc]
  exact (cap_diff (mul_pos hM (sqTail_pos n)) (u i n d) (w i n d)).trans
    (mul_le_mul_of_nonneg_left (he i n d) zero_le_two)

lemma cut_good (hM : 0 < M) (hu : Good S U) : Good S (fun z => cut M (U z)) :=
  ⟨fun i n d => (cap_cont (mul_pos hM (sqTail_pos n))).comp_continuousOn (hu.cont i n d),
    M,hM.le,fun _ _ => cut_bound hM _⟩

end Tracks
end DelayedHopf
