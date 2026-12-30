module

public import HopfSolutions.Proof.DependRow

/-! Differentiation of the full ordered cubic in the complex center variable. -/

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

open Wiener Growth

lemma Hol.row (hu : Hol S U) (hr : 0 < r) (hb : ∀ w ∈ S, Fast.Budget m r A (U w)) (i d) :
    Row S (fun w => line (U w) i d) (A/r^d) := by
  refine ⟨fun n => hu i n d,fun w hw T => ?_⟩
  have h := hb w hw
  rw [le_div_iff₀ (pow_pos hr _),Finset.sum_mul]
  by_cases hd : d ≤ m
  · refine (Finset.sum_le_sum fun n _ => ?_).trans (h.bound i T)
    exact (pnorm_point hr.le hd (U w i n)).trans
      (le_mul_of_one_le_left (pnorm_nn hr.le _ _) (freq_one n))
  simpa [line,h.cut i _ d (not_le.mp hd)] using h.nn

lemma Hol.dz_lines (hu : Hol S U) (ho : IsOpen S) (hz : z ∈ S)
    (hr : 0 < r) (hb : ∀ w ∈ S, Fast.Budget m r A (U w)) : Lines (dz U z) := by
  obtain ⟨R,hR,hs⟩ := Metric.isOpen_iff.mp ho z hz
  have ht := (closedBall_subset_ball (half_lt_self hR)).trans hs
  exact (hu.dz_bound ho (half_pos hR) ht hr.le fun _ hw => hb _ (ht hw)).lines hr

lemma Hol.at_point (hu : Hol S U) (ho : IsOpen S) (hz : z ∈ S) (i n d) :
    HasDerivAt (fun ξ => U ξ i n d) (dz U z i n d) z :=
  ((hu i n d).differentiableAt (ho.mem_nhds hz)).hasDerivAt

lemma Hol.cubic_d (hu : Hol S U) (ho : IsOpen S) (hz : z ∈ S)
    (hr : 0 < r) (hb : ∀ w ∈ S, Fast.Budget m r A (U w)) (i n d) :
    HasDerivAt (fun ξ => DelayedHopf.cubic (U ξ) i n d) (tangent (U z) (dz U z) i n d) z := by
  have hv := hu.dz_lines ho hz hr hb
  have hw := (hb z hz).lines hr
  have hd := hu.at_point ho hz
  simp only [Tracks.cubic_eq,tangent,Tracks.triple,Pi.add_apply,← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum (fun j _ => HasDerivAt.fun_sum (fun k _ => ?_))
  have h₁ := hu.row hr hb i j
  have h₂ := hu.row hr hb i k
  have ht := hu.row hr hb i.other (d-j-k)
  have hs := conv_summable (hv i j) (hw i k)
  have hs' := conv_summable (hw i j) (hv i k)
  have hh : ∀ n, HasDerivAt (fun w => conv (line (U w) i j) (line (U w) i k) n)
      ((conv (line (dz U z) i j) (line (U z) i k) +
        conv (line (U z) i j) (line (dz U z) i k)) n) z :=
    h₁.product_d h₂ ho hz (hv i j) (hv i k) (fun n => hd i n j) (fun n => hd i n k)
  have hh' := (h₁.product h₂ ho).product_d ht ho hz
    (p := conv (line (dz U z) i j) (line (U z) i k) +
        conv (line (U z) i j) (line (dz U z) i k)) (hs.add hs') (hv i.other _)
    hh (fun n => hd i.other n _) n
  rw [conv_add1 hs hs' (hw i.other _)] at hh'
  exact hh'

end Dependence
end DelayedHopf
