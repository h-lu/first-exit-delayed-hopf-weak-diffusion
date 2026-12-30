module

public import HopfSolutions.Proof.DependDerivative

/-! Commutation with parameter differentiation on a closed real interval. -/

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
variable {ι : Type*} {l : Filter ι} {I : Set ℝ} {h : ℂ → ℂ}

lemma exchange {F G : ℂ → ℝ → ℂ}
    (ho : IsOpen S) (hz : z ∈ S) (hc : Convex ℝ I) (ht : t ∈ I)
    (hf : ∀ s ∈ I, DifferentiableOn ℂ (fun ξ => F ξ s) S)
    (hd : ∀ ξ ∈ S, ∀ s ∈ I, HasDerivWithinAt (F ξ) (G ξ s) I s)
    (hb : ∀ ξ ∈ S, ∀ s ∈ I, ‖G ξ s‖ ≤ K) :
    HasDerivWithinAt (fun s => deriv (fun ξ => F ξ s) z) (deriv (fun ξ => G ξ t) z) I t := by
  let Q := fun s ξ => slope (F ξ) t s
  have ha (s : ℝ) (hs : s ∈ I) (ξ : ℂ) (hξ : ξ ∈ S) :
      HasDerivAt (Q s) (slope (fun s => deriv (fun ξ => F ξ s) ξ) t s) ξ := by
    simp only [Q,slope_def_module]
    exact (((hf s hs).differentiableAt (ho.mem_nhds hξ)).hasDerivAt.sub
      ((hf t ht).differentiableAt (ho.mem_nhds hξ)).hasDerivAt).const_smul _
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine Tendsto.congr' (f₁ := fun s => deriv (Q s) z)
    (eventually_mem_nhdsWithin.mono fun s hs => (ha s hs.1 z hz).deriv) ?_
  refine derivative_limit (F := Q) (K := K) ho hz ?_ ?_ (fun ξ hξ =>
    hasDerivWithinAt_iff_tendsto_slope.mp (hd ξ hξ t ht))
  · filter_upwards [self_mem_nhdsWithin] with s hs ξ hξ
    exact (ha s hs.1 ξ hξ).differentiableAt.differentiableWithinAt
  filter_upwards [self_mem_nhdsWithin] with s hs ξ hξ
  have hp : 0 < ‖s-t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (show s ≠ t from hs.2))
  unfold Q
  rw [slope_def_module,norm_smul,norm_inv,inv_mul_le_iff₀ hp,mul_comm]
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (hd ξ hξ) (hb ξ hξ) hc ht hs.1

end Dependence
end DelayedHopf
