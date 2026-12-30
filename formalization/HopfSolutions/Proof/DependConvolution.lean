module

public import HopfSolutions.Proof.DependLimits

/-! Analyticity of convolution under a uniform ℓ¹ bound, without differentiating the tails. -/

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

open Wiener

lemma sum {ι : Type*} (I : Finset ι) {F : ℂ → ι → ℂ}
    (h : ∀ i ∈ I, DifferentiableOn ℂ (fun z => F z i) S) :
    DifferentiableOn ℂ (fun z => ∑ i ∈ I, F z i) S := by
  convert DifferentiableOn.sum (A := fun i z => F z i) (u := I) h using 1
  funext z
  rw [Finset.sum_apply]

structure Row (S : Set ℂ) (f : ℂ → ℤ → ℂ) (A : ℝ) : Prop where
  diff : ∀ n, DifferentiableOn ℂ (fun z => f z n) S
  finite : ∀ z ∈ S, ∀ T : Finset ℤ, ∑ n ∈ T, ‖f z n‖ ≤ A

namespace Row
variable (hf : Row S f A) (hg : Row S g B)
include hf
lemma summable (hz : z ∈ S) : Summable (f z) :=
  Summable.of_norm (summable_of_sum_le (fun _ => norm_nonneg _) (hf.finite z hz))

lemma upper (hz : z ∈ S) : ∑' n, ‖f z n‖ ≤ A :=
  hasSum_le_of_sum_le (hf.summable hz).norm.hasSum (hf.finite z hz)

include hg
lemma conv_diff (ho : IsOpen S) (n : ℤ) :
    DifferentiableOn ℂ (fun z => conv (f z) (g z) n) S := by
  obtain ⟨T,hT⟩ := Filter.exists_seq_tendsto (atTop : Filter (Finset (Fiber n)))
  let F (j : ℕ) (z : ℂ) := ∑ p ∈ T j, f z p.val.1*g z p.val.2
  refine limit (F := F) (K := A*B) ho (fun j =>
    sum (T j) (fun p _ => (hf.diff _).mul (hg.diff _))) ?_ ?_
  · intro j z hz
    have ha := (hf.summable hz).norm
    have hc := (hg.summable hz).norm
    have h := major_sum ha hc (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    have h₀ := ha.mul_of_nonneg hc (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    have hm := h.summable.le_tsum n (fun _ _ => tsum_nonneg fun _ =>
      mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [h.tsum_eq] at hm
    apply (norm_sum_le ..).trans
    simp_rw [norm_mul]
    apply le_trans _ (hm.trans (mul_le_mul (hf.upper hz) (hg.upper hz)
      (tsum_nonneg fun _ => norm_nonneg _) ((tsum_nonneg fun _ => norm_nonneg _).trans (hf.upper hz))))
    exact (h₀.subtype _).sum_le_tsum _ (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro z hz
  rw [conv_fiber]
  exact (((prod_summable (hf.summable hz) (hg.summable hz)).subtype _).hasSum).comp hT

lemma product (ho : IsOpen S) : Row S (fun z => conv (f z) (g z)) (A*B) := by
  refine ⟨hf.conv_diff hg ho,fun z hz T => ?_⟩
  have ha := hf.summable hz
  have hb := hg.summable hz
  have h := major_sum ha.norm hb.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hle (n : ℤ) : ‖conv (f z) (g z) n‖ ≤ major (fun k => ‖f z k‖) (fun k => ‖g z k‖) n := by
    simpa only [one_mul] using conv_major (w := fun _ => 1) ha hb ha.norm hb.norm
      (fun _ => zero_le_one) (fun _ _ => by simp) (fun _ => by simp) (fun _ => by simp) n
  exact (Finset.sum_le_sum (fun n _ => hle n)).trans <|
    (sum_le_hasSum T (fun n _ => (norm_nonneg _).trans (hle n)) h).trans
      (mul_le_mul (hf.upper hz) (hg.upper hz) (tsum_nonneg fun _ => norm_nonneg _)
        ((tsum_nonneg fun _ => norm_nonneg _).trans (hf.upper hz)))
end Row

end Dependence
end DelayedHopf
