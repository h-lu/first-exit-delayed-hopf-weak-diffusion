module

public import HopfSolutions.Proof.ShiftDamping

/-! Two stages of angular smoothing for a fixed mixed path. -/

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

def Moment (m : ℕ) (r T : ℝ) (Y : ℝ → Jet) (k : ℕ) (B : ℝ) :=
  ∀ t ∈ Icc 0 T, ∀ i n, freq n^k*pnorm m r (Y t i n) ≤ B*Cells.sqTail n

lemma Moment.gain (h : Moment m r T Y k₁ B) (hr : 0 < r)
    (ht : t ∈ Icc 0 T) (hc : Short m (Y t)) :
    Gain k₁ (Y t) (B/floorWeight r m) := by
  intro i n d
  have hp := freq_pos n
  by_cases hd : d ≤ m
  · exact (point_bound hr hd (h _ ht i n) (by positivity)).trans_eq (by ring)
  have hh : 0 ≤ B := nonneg_of_mul_nonneg_left ((mul_nonneg (pow_nonneg hp.le _)
    (pnorm_nn hr.le _ _)).trans (h _ ht i n)) (Cells.sqTail_pos n)
  rw [hc i n d (not_le.mp hd),norm_zero,mul_zero]
  exact mul_nonneg (div_nonneg hh (floor_pos hr _).le) (Cells.sqTail_pos n).le

lemma low_mode (hr : 0 ≤ r) (hp : Fast.Budget m r A P) (i) (hn : freq n ≤ D) (k : ℕ) :
    freq n^k * pnorm m r (P i n) ≤ D^(k+2)*A*Cells.sqTail n := by
  have ht := (mass hr hp).mode i n
  have ha := hp.nn
  have hn' := freq_pos n
  change _ ≤ _ * (1/freq n^2)
  rw [mul_one_div,le_div_iff₀ (sq_pos_of_pos hn')]
  apply le_trans _ (mul_le_mul (pow_le_pow_left₀ hn'.le hn (k+2)) ht (pnorm_nn hr _ _)
    (by have := hn'.trans_le hn; positivity))
  exact le_of_eq (by rw [pow_add]; ring)

namespace Solution
variable (h : Solution G₁ m r T K C M H A P Y)
include h

lemma improve (hj : k₁ ≤ 2) (hp : Gain 2 P B)
    (hD : 0 ≤ D) (hf : ∀ t ∈ Icc 0 T, ∀ i n, n ≠ 0 →
      freq n^k₁*pnorm m r (extraLoad G₁ (Y t) i n) ≤ D) :
    ∃ L ≥ (0:ℝ), Moment m r T Y k₁ L := by
  have hK := h.heat.one
  have hB := hp.bound.nn
  have hA := (h.path.budget _ (left_mem_Icc.mpr h.time)).nn
  have hv := volume_nn m h.radius.le
  let U := max 2 (2*K*C)
  have hU : 2 ≤ U := le_max_left ..
  let L := max (U^(k₁+2)*A) (B*volumeCost m r+2*K*D)
  have hL : 0 ≤ L := le_max_of_le_right (by positivity)
  refine ⟨L,hL,fun t ht i n => ?_⟩
  by_cases hn : freq n ≤ U
  · exact (low_mode h.radius.le (h.path.budget t ht) i hn k₁).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Cells.sqTail_pos n).le)
  have hg := hU.trans_lt (not_le.mp hn)
  have hc : 2*K*C ≤ freq n := (le_max_right ..).trans (not_le.mp hn).le
  have hn' : n ≠ 0 := by rintro rfl; norm_num [freq] at hg
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) (Cells.sqTail_pos n).le)
  exact h.high ht hD (mul_nonneg hB hv) (pow_pos (freq_pos n) _) hg hc
    (gain_norm h.radius.le (hp.lower hj) m i n) (fun s hs => hf s hs i n hn')

lemma base (hp : Gain 2 P B) : ∃ L ≥ (0:ℝ), Moment m r T Y 0 L := by
  have hH := (h.source .direct).nn
  have hM := h.cubic
  have hA := (h.path.budget _ (left_mem_Icc.mpr h.time)).nn
  apply h.improve (Nat.zero_le _) hp (show 0 ≤ M*A^3+H by positivity)
  intro t ht i n _
  have hu := h.path.budget _ ht
  have hv := Fast.System.react_bound h.radius.le hM h.factor
    (cubic_est (hu.lines h.radius) h.radius hu.bound)
  simpa only [extraLoad,Finset.sum_singleton,line,pow_zero,one_mul] using
    Fast.add_control h.radius.le (fun _ => le_rfl) hv h.source i {n}

lemma smooth (hp : Gain 2 P B) (h₀ : ∀ i n, n ≠ 0 → G₁.feed i n = 0) :
    ∃ L ≥ (0:ℝ), Moment m r T Y 2 L := by
  obtain ⟨W,hW,hw⟩ := h.base hp
  let D := W/floorWeight r m
  have hD : 0 ≤ D := div_nonneg hW (floor_pos h.radius _).le
  have hM := h.cubic
  have hv := volume_nn m h.radius.le
  have hf := fee_pos m
  apply h.improve le_rfl hp (show 0 ≤ M*(fee m*D*D*D*volumeCost m r) by positivity)
  intro t ht i n hn
  have hu : Bound (Y t) D := (hw.gain h.radius ht (h.path.budget t ht).cut).bound
  have h₁ := weighted_norm (A := freq n^2) (B := fee m*D*D*D) (m := m)
      (f := cubic (Y t) i n) h.radius.le (fun d hd => by
    have hh := triple_bound hu hu hu hd i n
    change ‖cubic (Y t) i n d‖ ≤ _ * (1/freq n^2) at hh
    rwa [mul_comm,← le_div_iff₀ (sq_pos_of_pos (freq_pos n)),← mul_one_div])
  simp only [extraLoad,Pi.add_apply,h₀ i n hn,add_zero,Fast.System.react,pnorm_scale]
  rw [mul_left_comm]
  exact mul_le_mul (h.factor i) h₁ (mul_nonneg (sq_nonneg _) (pnorm_nn h.radius.le _ _)) hM

end Solution

end Shift
end DelayedHopf
