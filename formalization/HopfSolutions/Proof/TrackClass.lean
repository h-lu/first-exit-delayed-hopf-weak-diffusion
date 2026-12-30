module

public import HopfSolutions.Proof.TrackBudget

/-! A coefficient space for the fixed-parameter integral construction, with a summable angular tail. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Tracks

open Passage Cells

variable {a : Data} {x y s r k c L M C D : ℝ} {v q z : ℂ} {f g : ℂ → ℂ}
variable {i : Channel} {n : ℤ} {d m : ℕ} {u w : Jet} {U V : ℂ → Jet} {S : Set ℂ}

def Bound (u : Jet) (M : ℝ) : Prop := ∀ i n d, ‖u i n d‖ ≤ M * sqTail n

lemma Bound.nn (h : Bound u M) : 0 ≤ M :=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h .direct 0 0)) (sqTail_pos _)

lemma Bound.mono (hu : Bound u M) (h : M ≤ D) : Bound u D :=
  fun i n d => (hu i n d).trans (mul_le_mul_of_nonneg_right h (sqTail_pos n).le)

lemma Bound.add (hu : Bound u M) (hw : Bound w D) : Bound (u+w) (M+D) := by
  intro i n d
  rw [add_mul]
  exact (norm_add_le (u i n d) (w i n d)).trans (add_le_add (hu ..) (hw ..))

lemma Bound.sub (hu : Bound u M) (hw : Bound w D) : Bound (u-w) (M+D) := by
  intro i n d
  rw [add_mul]
  exact (norm_sub_le (u i n d) (w i n d)).trans (add_le_add (hu ..) (hw ..))

lemma Bound.smul (hu : Bound u M) (z : ℂ) : Bound (z • u) (‖z‖*M) := by
  intro i n d
  simp only [Pi.smul_apply,smul_eq_mul,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hu i n d) (norm_nonneg _)

lemma zero_bound : Bound 0 0 := by simp [Bound]

lemma Bound.sum (hu : Bound u M) (i : Channel) (d : ℕ) :
    Summable (fun n => u i n d) := (sqTail_sum.mul_left M).of_norm_bounded (fun n => hu i n d)

lemma Bound.limit {f : ℕ → Jet} (h : ∀ n, Bound (f n) M)
    (ht : ∀ i j d, Tendsto (fun n => f n i j d) atTop (𝓝 (u i j d))) : Bound u M :=
  fun i j d => le_of_tendsto (ht i j d).norm (Eventually.of_forall fun n => h n i j d)

structure Good (S : Set ℂ) (U : ℂ → Jet) : Prop where
  cont : ∀ i n d, ContinuousOn (fun z => U z i n d) S
  bounded : ∃ M ≥ (0:ℝ), ∀ z ∈ S, Bound (U z) M

lemma good_zero (S : Set ℂ) : Good S 0 :=
  ⟨fun _ _ _ => continuousOn_const,0,le_rfl,fun _ _ => zero_bound⟩

lemma Good.mono (hu : Good S U) {T : Set ℂ} (h : T ⊆ S) : Good T U := by
  obtain ⟨M,hM,hm⟩ := hu.bounded
  exact ⟨fun i n d => (hu.cont i n d).mono h,M,hM,fun _ hz => hm _ (h hz)⟩

lemma Good.sub (hu : Good S U) (hv : Good S V) : Good S (U-V) := by
  obtain ⟨M,hM,hm⟩ := hu.bounded
  obtain ⟨D,hD,hd⟩ := hv.bounded
  exact ⟨fun i n d => (hu.cont i n d).sub (hv.cont i n d),M+D,add_nonneg hM hD,
    fun z hz => (hm z hz).sub (hd z hz)⟩

def Near (a : Data) (x y k M : ℝ) (U V : ℂ → Jet) :=
  ∀ z ∈ triangle a x y, Bound (U z - V z) (M*pace x k z.re)

lemma Near.mono (hu : Near a x y k M U V) (h : M ≤ D) : Near a x y k D U V :=
  fun z hz => (hu z hz).mono (mul_le_mul_of_nonneg_right h (pace_pos ..).le)

lemma Near.add {W : ℂ → Jet} (hu : Near a x y k M U V) (hv : Near a x y k D V W) :
    Near a x y k (M+D) U W := by
  intro z hz
  rw [add_mul,← sub_add_sub_cancel (U z) (V z) (W z)]
  exact (hu _ hz).add (hv _ hz)

lemma Good.near (hu : Good (triangle a x y) U) (hv : Good (triangle a x y) V) (hk : 0 ≤ k) :
    ∃ M ≥ (0:ℝ), Near a x y k M U V := by
  obtain ⟨M,hM,hm⟩ := (hu.sub hv).bounded
  exact ⟨M,hM,fun z hz => (hm z hz).mono (le_mul_of_one_le_right hM (pace_one hk hz.1))⟩

lemma Near.good (hu : Near a x y k M U V) (hk : 0 ≤ k) (hM : 0 ≤ M)
    (hc : ∀ i n d, ContinuousOn (fun z => U z i n d) (triangle a x y))
    (hv : Good (triangle a x y) V) : Good (triangle a x y) U := by
  obtain ⟨D,hD,hd⟩ := hv.bounded
  refine ⟨hc,M*pace x k y+D,add_nonneg (mul_nonneg hM (pace_pos ..).le) hD,fun z hz => ?_⟩
  simpa using ((hu z hz).mono (mul_le_mul_of_nonneg_left (pace_le hk hz.2.1) hM)).add (hd z hz)

end Tracks
end DelayedHopf
