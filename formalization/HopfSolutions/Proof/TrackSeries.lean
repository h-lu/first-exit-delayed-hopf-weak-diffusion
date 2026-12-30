module

public import HopfSolutions.Proof.TrackSmooth
public import Mathlib.Analysis.Normed.Group.Tannery

/-! Differentiation of an absolutely convergent series on a closed interval, including both endpoints. -/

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
variable {R W R' : ℂ → Jet} {δ J : ℝ}

variable {I : Set ℝ}
open Wiener

lemma dsum {ι : Type*} {f g : ι → ℝ → ℂ} {p : ι → ℝ}
    (hs : Convex ℝ I) (ht : t ∈ I)
    (hf : ∀ r ∈ I, Summable (fun n => f n r))
    (hd : ∀ n r, r ∈ I → HasDerivWithinAt (f n) (g n r) I r)
    (hp : Summable p) (hb : ∀ n r, r ∈ I → ‖g n r‖ ≤ p n) :
    HasDerivWithinAt (fun r => ∑' n, f n r) (∑' n, g n t) I t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have he {r} (hr : r ∈ I) : slope (fun r => ∑' n, f n r) t r = ∑' n, slope (f n) t r := by
    simp_rw [slope_def_module]
    exact ((((hf r hr).hasSum.sub (hf t ht).hasSum).const_smul ((r-t)⁻¹))).tsum_eq.symm
  refine Tendsto.congr' (f₁ := fun r => ∑' n, slope (f n) t r)
    (eventually_mem_nhdsWithin.mono fun r hr => (he hr.1).symm) ?_
  refine tendsto_tsum_of_dominated_convergence hp
    (fun n => hasDerivWithinAt_iff_tendsto_slope.mp (hd n t ht)) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr n
  have hx : 0 < ‖r-t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (show r ≠ t from hr.2))
  rw [slope_def_module,norm_smul,norm_inv,inv_mul_le_iff₀ hx,mul_comm]
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (hd n) (hb n) hs ht hr.1

structure Row (I : Set ℝ) (u v : ℝ → ℤ → ℂ) : Prop where
  bound : ∃ A ≥ (0:ℝ), ∀ r ∈ I, ∀ n, ‖u r n‖ ≤ A*sqTail n ∧ ‖v r n‖ ≤ A*sqTail n
  deriv : ∀ n r, r ∈ I → HasDerivWithinAt (fun s => u s n) (v r n) I r

namespace Row
variable {p e l j : ℝ → ℤ → ℂ}

lemma sum (h : Row I p e) (ht : t ∈ I) : Summable (p t) ∧ Summable (e t) := by
  obtain ⟨M,_,hm⟩ := h.bound
  exact ⟨(sqTail_sum.mul_left _).of_norm_bounded fun n => (hm t ht n).1,
    (sqTail_sum.mul_left _).of_norm_bounded fun n => (hm t ht n).2⟩

lemma product (h : Row I p e) (h' : Row I l j) (hs : Convex ℝ I) :
    Row I (fun r => conv (p r) (l r)) (fun r => conv (e r) (l r) + conv (p r) (j r)) := by
  obtain ⟨M,hM,hm⟩ := h.bound
  obtain ⟨A,hA,ha⟩ := h'.bound
  have := alg_pos
  constructor
  · refine ⟨M*A*alg+M*A*alg,by positivity,fun r hr n => ?_⟩
    rw [add_mul]
    have hp := sqTail_pos n
    exact ⟨(tail_cover.conv hM hA (f := p r) (g := l r)
      (fun i => (hm r hr i).1) (fun i => (ha r hr i).1) n).trans (le_add_of_nonneg_right
        (by positivity)),
      (norm_add_le ..).trans (add_le_add
        (tail_cover.conv hM hA (f := e r) (g := l r)
          (fun i => (hm r hr i).2) (fun i => (ha r hr i).1) n)
        (tail_cover.conv hM hA (f := p r) (g := j r)
          (fun i => (hm r hr i).1) (fun i => (ha r hr i).2) n))⟩
  intro n r hr
  have hp := h.sum hr
  have hl := h'.sum hr
  simp only [Pi.add_apply,conv_fiber]
  have ha₁ : Summable (fun i : Fiber n => e r i.val.1 * l r i.val.2) := (prod_summable hp.2 hl.1).subtype _
  have ha₂ : Summable (fun i : Fiber n => p r i.val.1 * j r i.val.2) := (prod_summable hp.1 hl.2).subtype _
  rw [← ha₁.tsum_add ha₂]
  apply dsum (f := fun i : Fiber n => fun t => p t i.val.1*l t i.val.2)
    (g := fun i : Fiber n => fun t => e t i.val.1*l t i.val.2 + p t i.val.1*j t i.val.2)
    hs hr (fun t ht => (prod_summable (h.sum ht).1 (h'.sum ht).1).subtype _)
    (fun i t ht => (h.deriv _ _ ht).mul (h'.deriv _ _ ht))
    ((tail_cover.fiber n).mul_left (M*A+M*A)).summable
  intro i t ht
  rw [add_mul,mul_mul_mul_comm M A]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul]
  have := sqTail_pos i.val.1
  exact add_le_add
    (mul_le_mul (hm t ht _).2 (ha t ht _).1 (norm_nonneg _) (by positivity))
    (mul_le_mul (hm t ht _).1 (ha t ht _).2 (norm_nonneg _) (by positivity))
end Row

end Tracks
end DelayedHopf
