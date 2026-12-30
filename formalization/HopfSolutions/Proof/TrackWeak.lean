module

public import HopfSolutions.Proof.TrackReady

/-! Removal estimates use the first angular moment at fixed positive spatial radius. -/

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
variable {G H : ℂ → Jet} {t : ℝ}

def Short (m : ℕ) (u : Jet) := ∀ i n d, m < d → u i n d = 0

lemma short_iff : Short m u ↔ truncate m u = u := by
  constructor
  · intro h
    funext i n d
    by_cases hd : d ≤ m
    · simp [truncate,hd]
    simp [truncate,hd,h i n d (lt_of_not_ge hd)]
  intro h i n d hd
  simpa [truncate,not_le_of_gt hd] using
    (congrFun (congrFun (congrFun h i) n) d).symm

lemma short_trunc (m : ℕ) (u : Jet) : Short m (truncate m u) :=
  fun _ _ _ hd => ite_eq_right (not_le_of_gt hd)

def Weak (u : Jet) (D : ℝ) := ∃ p : ℤ → ℝ, Summable p ∧ (∑' n, p n) ≤ D ∧
  ∀ i n d, freq n * ‖u i n d‖ ≤ p n

lemma Weak.cut (hu : Weak u D) (h : 0 < M) : Weak (cut M u) D := by
  obtain ⟨p,hp,he,hb⟩ := hu
  exact ⟨p,hp,he,fun i n d => (mul_le_mul_of_nonneg_left
    (cap_norm (mul_pos h (sqTail_pos n)) (u i n d)) (freq_pos n).le).trans (hb i n d)⟩

lemma Weak.point (hu : Weak u D) (i n d) : freq n * ‖u i n d‖ ≤ D := by
  obtain ⟨p,hp,he,hb⟩ := hu
  have hh (j : ℤ) : 0 ≤ p j := (mul_nonneg (freq_pos j).le (norm_nonneg _)).trans (hb i j d)
  exact (hb i n d).trans ((hp.le_tsum n (fun j _ => hh j)).trans he)

lemma Weak.coord (hu : Weak u D) (i n d) : ‖u i n d‖ ≤ D :=
  (le_mul_of_one_le_left (norm_nonneg _) (freq_one n)).trans (hu.point i n d)

lemma Weak.nn (hu : Weak u D) : 0 ≤ D :=
  (norm_nonneg _).trans (hu.coord .direct 0 0)

lemma Weak.spec (hu : Weak u D) (i d) :
    ∃ t : Modes, (∀ n, t n = u i n d) ∧ ‖t‖ ≤ D := by
  obtain ⟨p,hp,he,hb⟩ := hu
  have ht (n : ℤ) : ‖u i n d‖ ≤ p n :=
    (le_mul_of_one_le_left (norm_nonneg _) (freq_one n)).trans (hb i n d)
  exact ⟨Arc.pack (hp.of_norm_bounded ht),fun _ => rfl,(Arc.norm_le_of_sum hp.hasSum ht).trans he⟩

lemma Weak.cubic (hu : Weak u D) (hd : d ≤ m) (i n) :
    ‖cubic u i n d‖ ≤ ((m:ℝ)+1)^2 * D^3 := by
  have hp := hu.nn
  have he (j k r : ℕ) :
      ‖conv (conv (line u i j) (line u i k)) (line u i.other r) n‖ ≤ D^3 := by
    obtain ⟨p,hp',hp₁⟩ := hu.spec i j
    obtain ⟨q,hq',hq₁⟩ := hu.spec i k
    obtain ⟨t,ht',ht₁⟩ := hu.spec i.other r
    unfold line
    simp_rw [← hp',← hq',← ht']
    apply (Arc.coord (Arc.mul (Arc.mul p q) t) n).trans
    rw [pow_succ,sq]
    exact (Arc.mul_norm ..).trans (mul_le_mul ((Arc.mul_norm ..).trans
      (mul_le_mul hp₁ hq₁ (norm_nonneg _) hp)) ht₁ (norm_nonneg _) (mul_nonneg hp hp))
  unfold DelayedHopf.cubic
  apply (norm_sum_le ..).trans
  apply (Finset.sum_le_sum (g := fun _ => ((m:ℝ)+1)*D^3) ?_).trans
  · rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,sq,mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hd 1) (by positivity)
  intro j _
  apply (norm_sum_le ..).trans
  apply (Finset.sum_le_sum (g := fun _ => D^3) (fun k _ => he j k _)).trans
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right ((Nat.sub_le d j).trans hd) 1)
    (by positivity)

def floorWeight (r : ℝ) (m : ℕ) := (min 1 r)^m

lemma floor_pos (hr : 0 < r) (m : ℕ) : 0 < floorWeight r m :=
  pow_pos (lt_min zero_lt_one hr) _

lemma weak_jet (hu : JetBound m s D u) (hr : 0 < r) (hs : r ≤ s) :
    Weak u (D/floorWeight r m) := by
  have hf := floor_pos hr m
  have hp := hr.trans_le hs
  refine ⟨fun n => jetMass m s u n/floorWeight r m,hu.2.1.div_const _,?_,?_⟩
  · rw [tsum_div_const]
    exact div_le_div_of_nonneg_right hu.2.2 hf.le
  intro i n d
  rw [le_div_iff₀ hf,mul_assoc,jetMass]
  apply mul_le_mul_of_nonneg_left _ (freq_pos n).le
  by_cases hd : d ≤ m
  · apply le_trans _ (Finset.single_le_sum (f := fun j =>
      (‖u .direct n j‖+‖u .reflected n j‖)*s^j)
      (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hd)))
    have hw : floorWeight r m ≤ s^d :=
      (pow_le_pow_of_le_one (lt_min zero_lt_one hr).le (min_le_left ..) hd).trans
        (pow_le_pow_left₀ (lt_min zero_lt_one hr).le ((min_le_right ..).trans hs) _)
    apply mul_le_mul _ hw hf.le (by positivity)
    cases i
    · exact le_add_of_nonneg_right (norm_nonneg _)
    exact le_add_of_nonneg_left (norm_nonneg _)
  rw [short_iff.mpr hu.1 i n d (lt_of_not_ge hd),norm_zero,zero_mul]
  exact Finset.sum_nonneg (fun _ _ => by positivity)

end Tracks
end DelayedHopf
