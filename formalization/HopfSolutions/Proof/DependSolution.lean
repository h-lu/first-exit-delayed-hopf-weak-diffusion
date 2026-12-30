module

public import HopfSolutions.Proof.DependPicard

/-! The limit agrees coefficientwise with every selected exact solution. -/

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

variable {P : Map} {W : ℂ → Path} {Y : Set ℂ} {ε : ℝ}

namespace Disk
variable (h : Disk a x y k M S P W z Y ε)
include h

lemma difference (hw : w ∈ Y) (j : ℕ) :
    Near a x y k ((M+M)*(1/2:ℝ)^j) (iter P (W z) j w) (W w) := by
  have hm := h.pos
  induction j with
  | zero =>
    intro t ht
    rw [pow_zero,mul_one]
    exact (((h.small (h.sub h.mem)).2 t ht).sub ((h.small (h.sub hw)).2 t ht)).mono
      (le_mul_of_one_le_right (by positivity) (pace_one h.nn ht.1))
  | succ j ih =>
    intro t ht
    rw [iter_succ,h.fixed w (h.sub hw) ht,pow_succ,← mul_assoc,mul_one_div]
    exact h.half w (h.sub hw) _ _ (h.stable hw j).1 (h.reserve (h.sub hw)) _ (by positivity) ih t ht

lemma convergence (hw : w ∈ Y) (ht : ξ ∈ triangle a x y) (i n d) :
    Tendsto (fun j => iter P (W z) j w ξ i n d) atTop (𝓝 (W w ξ i n d)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) (fun j => h.difference hw j ξ ht i n d)
  simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (M+M)).mul_const
      (pace x k ξ.re)).mul_const (sqTail n)

lemma solves (ht : ξ ∈ triangle a x y) : Hol Y (fun w => W w ξ) := by
  intro i n d
  exact limit (F := fun j w => iter P (W z) j w ξ i n d) h.isOpen
    (fun j => h.analytic j ξ ht i n d) (fun j w hw => (h.stable hw j).1.2 ξ ht i n d)
    (fun _ hw => h.convergence hw ht i n d)
end Disk

theorem Scheme.solution (h : Scheme a x y k M S P W) (ht : ξ ∈ triangle a x y) :
    Hol S (fun w => W w ξ) := by
  intro i n d z hz
  let ε := 1/pace x k y
  have he : 0 < ε := one_div_pos.mpr (pace_pos ..)
  obtain ⟨Y,hs,ho,hm,hr⟩ := h.residual hz (half_pos he)
  have h₀ : Disk a x y k M S P W z Y ε :=
    ⟨h,hs,hm,ho,he,(one_div_mul_cancel (pace_pos x k y).ne').le,hr⟩
  exact ((h₀.solves ht i n d).differentiableAt (ho.mem_nhds hm)).differentiableWithinAt

end Dependence
end DelayedHopf
