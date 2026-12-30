module

public import HopfSolutions.Proof.ShiftGain

/-! Summable time derivatives of the mixed solution up to both endpoints. -/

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

def rhs (G₁ : Fast.System) (t : ℝ) (P : Jet) : Jet :=
  fun i n d => -G₁.heat i n * P i n d + G₁.load t P i n d

def speed (G₁ : Fast.System) (m : ℕ) (Y : ℝ → Jet) (t : ℝ) :=
  truncate m (rhs G₁ t (Y t))

lemma symbol_bound (a : Data) (η : ℝ) :
    ∃ D ≥ (0:ℝ), ∀ i n, ‖Fast.symbol a η i n‖ ≤ D*freq n^2 := by
  let V := |a.D*eps η| * (N a η:ℝ)^2
  have hv : 0 ≤ V := by unfold V; positivity
  refine ⟨‖a.Λ‖*(1+V),by positivity,fun i n => ?_⟩
  have hn := freq_one n
  rw [Fast.symbol]
  split
  · rw [norm_zero]; positivity
  rw [norm_mul,norm_neg,Scaled.coeff_abs,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [omega,Int.cast_mul,mul_pow]
  apply (abs_sub ..).trans
  rw [abs_one,abs_mul,abs_mul ((n:ℝ)^2),abs_pow,abs_pow,sq_abs (N a η:ℝ)]
  have hf : |(n:ℝ)| ≤ freq n := le_add_of_nonneg_left zero_le_one
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hf 2) hv
  have hk := one_le_pow₀ hn (n := 2)
  unfold V at *
  linarith only [hh,hk]

namespace Solution
variable (h : Solution G₁ m r T K C M H A P Y)
include h

lemma derivative (ht : t ∈ Icc 0 T) (i n d) :
    HasDerivWithinAt (fun s => Y s i n d) (speed G₁ m Y t i n d) (Icc 0 T) t := by
  by_cases hd : d ≤ m
  · rw [speed,truncate,ite_eq_left hd]
    exact (h.solves i n d hd).2 t ht
  rw [speed,truncate,ite_eq_right hd]
  exact (hasDerivWithinAt_const t (Icc 0 T) (0:ℂ)).congr
    (fun _ hs => (h.path.budget _ hs).cut i n d (not_le.mp hd))
    ((h.path.budget _ ht).cut i n d (not_le.mp hd))

lemma speed_bound (hB : 0 ≤ B) (hg : Moment m r T Y 2 B)
    (hf : ∀ i n, n ≠ 0 → G₁.feed i n = 0)
    (hD : 0 ≤ D) (hd : ∀ i n, ‖G₁.heat i n‖ ≤ D*freq n^2) :
    ∃ L ≥ (0:ℝ), ∀ t ∈ Icc 0 T, Bound (speed G₁ m Y t) L := by
  let W := B/floorWeight r m
  let E := H/floorWeight r m
  have hw : 0 ≤ W := div_nonneg hB (floor_pos h.radius _).le
  have he : 0 ≤ E := div_nonneg (h.source .direct).nn (floor_pos h.radius _).le
  have hC := h.drift
  have hM := h.cubic
  have hv := fee_pos m
  let L := D*W+(C*W+M*(fee m*W*W*W)+E)
  have hl : 0 ≤ L := by unfold L; positivity
  refine ⟨L,hl,?_⟩
  intro t ht i n d
  have hs := (h.path.budget _ ht).cut
  have hu : Gain 2 (Y t) W := hg.gain h.radius ht hs
  have hn := Cells.sqTail_pos n
  rw [speed,truncate]
  split
  case isFalse => exact (norm_zero).le.trans (mul_nonneg hl hn.le)
  case isTrue h₀ =>
    have h₁ : ‖G₁.lin t (Y t) i n d‖ ≤ C*W*Cells.sqTail n := by
      have ht' := lin_mode h.radius hs (h.cost t ht i n)
      have hh : pnorm m r (G₁.lin t (Y t) i n) ≤ C*(B*Cells.sqTail n) := by
        apply ht'.trans
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
          (le_self_pow₀ (freq_one n) (by norm_num : (2:ℕ) ≠ 0)) (pnorm_nn h.radius.le _ _)).trans
          (hg _ ht i n)) hC
      have hy := point_bound h.radius h₀
        (show 1*pnorm m r (G₁.lin t (Y t) i n) ≤ C*(B*Cells.sqTail n)
          by rwa [one_mul]) zero_le_one
      rw [one_mul] at hy
      exact hy.trans_eq (by unfold W; ring)
    have h₂ : ‖G₁.feed i n d‖ ≤ E*Cells.sqTail n := by
      by_cases h₂ : n = 0
      · subst n
        simpa [E,Cells.sqTail,line] using
          (point_bound h.radius h₀ (A := 1) (B := H) (f := G₁.feed i 0)
            (by simpa only [Finset.sum_singleton,line] using h.source i {0}) zero_le_one)
      rw [hf i n h₂,Pi.zero_apply,norm_zero]
      exact mul_nonneg he hn.le
    simp only [rhs,Fast.System.load,Fast.System.react,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,L,add_mul]
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_neg]
    apply add_le_add
    · exact ((mul_le_mul_of_nonneg_right (hd i n) (norm_nonneg _)).trans (by
        rw [mul_assoc,mul_assoc]
        exact mul_le_mul_of_nonneg_left (hu i n d) hD))
    apply (norm_add_le ..).trans
    refine add_le_add ((norm_add_le ..).trans (add_le_add h₁ ?_)) h₂
    rw [norm_mul,mul_assoc M]
    exact mul_le_mul (h.factor i) (triple_bound hu.bound hu.bound hu.bound h₀ i n)
      (norm_nonneg _) hM
end Solution

namespace Solution
variable (h : Solution G₁ m r T K C M H A P Y)
include h

lemma regular (hp : Gain 2 P B) (hf : ∀ i n, n ≠ 0 → G₁.feed i n = 0)
    (hh : ∃ D ≥ (0:ℝ), ∀ i n, ‖G₁.heat i n‖ ≤ D*freq n^2) :
    ∃ L ≥ (0:ℝ), ∀ t ∈ Icc 0 T, Bound (Y t) L ∧ Bound (speed G₁ m Y t) L := by
  obtain ⟨D,hD,hd⟩ := hh
  obtain ⟨R,hR,hr⟩ := h.smooth hp hf
  obtain ⟨L,hL,hl⟩ := h.speed_bound hR hr hf hD hd
  exact ⟨max (R/floorWeight r m) L,le_max_of_le_right hL,fun _ ht =>
    ⟨(hr.gain h.radius ht (h.path.budget _ ht).cut).bound.mono (le_max_left ..),
      (hl _ ht).mono (le_max_right ..)⟩⟩

lemma rows (hp : Gain 2 P B) (hf : ∀ i n, n ≠ 0 → G₁.feed i n = 0)
    (hh : ∃ D ≥ (0:ℝ), ∀ i n, ‖G₁.heat i n‖ ≤ D*freq n^2) :
    Rows (Icc 0 T) Y (speed G₁ m Y) := by
  obtain ⟨L,hL,hl⟩ := h.regular hp hf hh
  exact fun i d => ⟨⟨L,hL,fun _ ht n => ⟨(hl _ ht).1 i n d,(hl _ ht).2 i n d⟩⟩,
    fun n _ ht => h.derivative ht i n d⟩

lemma speed_cont :
    ∀ i n d, ContinuousOn (fun t => speed G₁ m Y t i n d) (Icc 0 T) := by
  intro i n d
  by_cases hd : d ≤ m
  · simp only [speed,truncate,ite_eq_left hd,rhs]
    exact (continuousOn_const.mul (h.path.cont i n d)).add
      (Fast.System.load_cont h.cont h.radius h.path i n d)
  simp only [speed,truncate,ite_eq_right hd]
  exact continuousOn_const

end Solution

end Shift
end DelayedHopf
