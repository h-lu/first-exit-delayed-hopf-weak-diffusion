module

public import HopfSolutions.Proof.TrackLoads

/-! Well-posedness of the clipped system and its affine first variation in the summable coefficient class. -/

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
variable {P : Problem}
variable {η χ A E : ℝ} {X : Space} {F : Trace}
variable {b : Coeff} {K : ℝ}

variable {G : ℂ → Jet} {l : Jet}

lemma Coeff.var_sub (b : Coeff) (z : ℂ) (hu : Lines u) (hw : Lines w) (hl : Lines l) :
    b.variation z u w - b.variation z u l = b.variation z u (w-l) := by
  unfold variation
  rw [tangent_sub hw hu hl,← b.mix_sub]
  funext i n d
  by_cases hd : d ≤ b.m <;> simp [truncate,hd]

lemma Coeff.var_smul (b : Coeff) (z t : ℂ) (hu : Lines u) (hw : Lines w) :
    b.variation z u (t • w) = t • b.variation z u w := by
  unfold variation
  rw [tangent_smul hu hw,b.mix_smul]
  funext i n d
  by_cases hd : d ≤ b.m <;> simp [truncate,hd]

lemma Coeff.var_zero (b : Coeff) (z : ℂ) (hu : Lines u) : b.variation z u 0 = 0 := by
  simpa using (b.var_sub z hu hu hu).symm

lemma cubic_zero : cubic 0 = 0 := by
  rw [cubic_eq]
  simpa using triple_sub1 zero_bound.lines zero_bound.lines zero_bound.lines zero_bound.lines

namespace Size
variable (h : Size a x y b c K)
include h

lemma load_zero (z : ℂ) : Bound (b.load z 0) K := by
  intro i n d
  have ht := mul_pos h.pos (sqTail_pos n)
  by_cases hd : d ≤ b.m
  · by_cases hn : n = 0
    · simpa [Coeff.load,truncate,Coeff.mix,cubic_zero,hd,hn,sqTail] using h.feed i d hd
    simpa [Coeff.load,truncate,Coeff.mix,cubic_zero,hd,hn] using ht.le
  simpa [Coeff.load,truncate,hd] using ht.le

lemma time_bound (hu : Bound u M) : Bound (b.timePart u) (K*M) := by
  intro i n d
  by_cases hd : d ≤ b.m
  · rw [Coeff.timePart,truncate,ite_eq_left hd,norm_mul,mul_assoc]
    exact mul_le_mul (h.time i n) (hu i n d) (norm_nonneg _) h.pos.le
  rw [Coeff.timePart,truncate,ite_eq_right hd,norm_zero]
  exact mul_nonneg (mul_nonneg h.pos.le hu.nn) (sqTail_pos _).le

lemma prepare (hM : 0 < M) (hg : Good (wall a x y) G) :
    Ready a x y (b.clipped G M) c (2*factor K M b.m) := by
  refine ⟨h.valid,h.damp,mul_nonneg zero_le_two (factor_pos h.pos ..).le,h.re,hg,
    fun U hu => b.load_cont (cut_good hM hu),⟨K,h.pos.le,fun z _ => ?_⟩,?_⟩
  · dsimp [Coeff.clipped]
    rw [cut_zero hM]
    exact h.load_zero z
  intro z hz u w D _ _ hd i n d
  exact (h.load_diff hz (cut_bound hM u) (cut_bound hM w) (cut_diff hM hd) i n d).trans_eq
    (by ring)

lemma prepare_variation (hg : Good (wall a x y) G) (hu : Good (triangle a x y) U) :
    ∃ L, Ready a x y (b.varied G U) c L := by
  obtain ⟨A,hA,ha⟩ := hu.bounded
  refine ⟨factor K A b.m,h.valid,h.damp,(factor_pos h.pos ..).le,h.re,hg,
    fun V hv i n d => (b.variation_cont hu hv i n d).add
      (continuousOn_const.mul (b.time_cont hu i n d)),⟨K*A,mul_nonneg h.pos.le hA,?_⟩,?_⟩
  · intro z hz
    dsimp [Coeff.varied]
    rw [b.var_zero _ (hu.lines hz),zero_add]
    simpa using (h.time_bound (ha z hz)).smul Complex.I
  intro z hz u w D ⟨_,h₁⟩ ⟨_,h₂⟩ hd i n d
  change ‖((b.varied G U).rhs z u - (b.varied G U).rhs z w) i n d‖ ≤ _
  dsimp only [Coeff.varied]
  rw [add_sub_add_right_eq_sub,b.var_sub _ (hu.lines hz) h₁.lines h₂.lines]
  exact h.variation_bound hz (ha z hz) hd i n d

theorem solve (hM : 0 < M) (hg : Good (wall a x y) G) :
    ∃ U, (b.clipped G M).Solves a x y U := ⟨_,(h.prepare hM hg).solves⟩

theorem solve_variation (hg : Good (wall a x y) G) (hu : Good (triangle a x y) U) :
    ∃ V, (b.varied G U).Solves a x y V := by
  obtain ⟨_,hr⟩ := h.prepare_variation hg hu
  exact ⟨_,hr.solves⟩
end Size

end Tracks
end DelayedHopf
