module

public import HopfSolutions.Proof.DependConvolution
public import HopfSolutions.Proof.FastBudget

/-! Holomorphic jets and the full two-channel ordered cubic, in both coefficient norms. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Dependence

open Tracks Cells Passage Metric
variable {a : Data} {b : Setup} {x y s t r k c L M C D A B K R T η χ : ℝ}
variable {z w ξ : ℂ} {i : Channel} {n : ℤ} {d m : ℕ} {u v : Jet} {S : Set ℂ}
variable {U V G : ℂ → Jet} {f g : ℂ → ℤ → ℂ}

open Spectral

def Hol (S : Set ℂ) (U : ℂ → Jet) :=
  ∀ i n d, DifferentiableOn ℂ (fun z => U z i n d) S

lemma cubic (ho : IsOpen S) (h : ∀ i d, ∃ M, Row S (fun z => line (U z) i d) M) :
    Hol S (fun z => DelayedHopf.cubic (U z)) := by
  intro i n d
  simp only [cubic_eq]
  refine sum _ (fun j _ => sum _ fun k _ => ?_)
  obtain ⟨_,ha⟩ := h i j
  obtain ⟨_,hb⟩ := h i k
  obtain ⟨_,hc⟩ := h i.other (d-j-k)
  exact (ha.product hb ho).conv_diff hc ho n

lemma Hol.tracks (hu : Hol S U) (ho : IsOpen S) (hb : ∀ z ∈ S, Bound (U z) A) :
    Hol S (fun z => DelayedHopf.cubic (U z)) := by
  apply cubic ho
  intro i d
  refine ⟨∑' n, A*sqTail n,fun n => hu i n d,fun z hz T => ?_⟩
  exact (Finset.sum_le_sum (fun n _ => hb z hz i n d)).trans
    ((sqTail_sum.mul_left A).sum_le_tsum _ fun n _ => (norm_nonneg _).trans (hb z hz i n d))

lemma Hol.fast (hu : Hol S U) (ho : IsOpen S) (hr : 0 < r)
    (hb : ∀ z ∈ S, Fast.Budget m r A (U z)) : Hol S (fun z => DelayedHopf.cubic (U z)) := by
  apply cubic ho
  intro i d
  refine ⟨A/r^d,fun n => hu i n d,fun z hz T => ?_⟩
  have h := hb z hz
  rw [le_div_iff₀ (pow_pos hr _),Finset.sum_mul]
  by_cases hd : d ≤ m
  · refine (Finset.sum_le_sum fun n _ => ?_).trans (h.bound i T)
    exact (Growth.pnorm_point hr.le hd (U z i n)).trans
      (le_mul_of_one_le_left (Growth.pnorm_nn hr.le _ _) (freq_one n))
  simpa [line,h.cut i _ d (not_le.mp hd)] using h.nn

end Dependence
end DelayedHopf
