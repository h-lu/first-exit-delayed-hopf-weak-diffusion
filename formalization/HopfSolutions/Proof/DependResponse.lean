module

public import HopfSolutions.Proof.DependCubic
public import HopfSolutions.Proof.FastEquation

/-! Holomorphic dependence of forward and backward heat responses at every fixed time. -/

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

open Fast
open DelayedHopf.Growth hiding amp part
variable {P : ℂ → Jet} {W : ℂ → ℝ → Jet} {H : ℝ}
variable {Z : ℂ → ℂ} {b₀ : ℂ → Channel → ℕ → ℂ}

lemma weighted_integral {f : ℂ → ℝ → ℂ} {q : ℝ → ℂ} (hS : IsOpen S)
    (hx : x ∈ Icc 0 T) (hy : y ∈ Icc 0 T)
    (ha : ∀ t ∈ Icc 0 T, DifferentiableOn ℂ (fun ξ => f ξ t) S)
    (hc : ∀ ξ ∈ S, ContinuousOn (f ξ) (Icc 0 T)) (hq : ContinuousOn q (Icc 0 T))
    (hb : ∀ ξ ∈ S, ∀ t ∈ Icc 0 T, ‖f ξ t‖ ≤ K) :
    DifferentiableOn ℂ (fun ξ => ∫ t in x..y, q t*f ξ t) S := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hq
  have h {u v} (hu : u ∈ Icc 0 T) (hv : v ∈ Icc 0 T) (he : u ≤ v) :
      DifferentiableOn ℂ (fun ξ => ∫ t in u..v, q t*f ξ t) S := by
    have hi := Icc_subset_Icc hu.1 hv.2
    refine integral (K := B*K) hS he (fun t ht => (ha t (hi ht)).const_mul _)
      (fun ξ hξ => (hq.mul (hc ξ hξ)).mono hi) ?_
    intro ξ hξ t ht
    rw [norm_mul]
    exact mul_le_mul (hB t (hi ht)) (hb ξ hξ t (hi ht)) (norm_nonneg _)
      ((norm_nonneg _).trans (hB t (hi ht)))
  rcases le_total x y with he|he
  · exact h hx hy he
  simp_rw [intervalIntegral.integral_symm y x]
  exact (h hy hx he).neg

lemma propagation {p : Channel → ℤ → ℂ} (ho : IsOpen S)
    (ht : t ∈ Icc 0 T) (hr : 0 < r) (hp : Hol S P)
    (hw : ∀ z ∈ S, Coherent (Icc 0 T) (W z))
    (hb : ∀ z ∈ S, ∀ s ∈ Icc 0 T, Control m r (fun _ => 1) (W z s) B)
    (ha : ∀ s ∈ Icc 0 T, Hol S (fun z => W z s)) :
    Hol S (fun z => propagate m T p (P z) (W z) t) := by
  intro i n d
  by_cases hd : d ≤ m
  · simp only [propagate,truncate,ite_eq_left hd,Pi.add_apply,homogeneous,response]
    apply DifferentiableOn.add
    · apply DifferentiableOn.const_mul
      simp only [datum]
      split_ifs
      · exact differentiableOn_const _
      exact hp i n d
    apply weighted_integral (f := fun z s => W z s i n d) (K := B/r^d) ho
      (start_mem (ht.1.trans ht.2) n) ht (fun s hs => ha s hs i n d)
      (fun z hz => hw z hz i n d) (by unfold Tracks.kernel; fun_prop)
    intro z hz s hs
    rw [le_div_iff₀ (pow_pos hr _)]
    refine (pnorm_point hr.le hd (W z s i n)).trans ?_
    simpa [Tracks.line] using hb z hz s hs i {n}
  simp only [propagate,truncate,ite_eq_right hd]
  exact differentiableOn_const _

end Dependence
end DelayedHopf
