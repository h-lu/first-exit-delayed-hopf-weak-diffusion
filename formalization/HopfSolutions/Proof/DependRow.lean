module

public import HopfSolutions.Proof.DependBudget
public import HopfSolutions.Proof.TrackCubicD

/-! Product rule for convolution of locally summable holomorphic families. -/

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

open Wiener

lemma Row.product_d {p q : ℤ → ℂ} (hf : Row S f A) (hg : Row S g B)
    (ho : IsOpen S) (hz : z ∈ S)
    (hp : Summable p) (hq : Summable q)
    (hd : ∀ n, HasDerivAt (fun w => f w n) (p n) z)
    (he : ∀ n, HasDerivAt (fun w => g w n) (q n) z) (n : ℤ) :
    HasDerivAt (fun w => conv (f w) (g w) n) (conv p (g z) n + conv (f z) q n) z := by
  obtain ⟨T,hT⟩ := Filter.exists_seq_tendsto (atTop : Filter (Finset (Fiber n)))
  let F (j : ℕ) (w : ℂ) := ∑ a ∈ T j, f w a.val.1*g w a.val.2
  have ha (j : ℕ) : DifferentiableOn ℂ (F j) S :=
    sum (T j) (fun a _ => (hf.diff _).mul (hg.diff _))
  have hb (j : ℕ) (w : ℂ) (hw : w ∈ S) : ‖F j w‖ ≤ A*B := by
    have h₁ := (hf.summable hw).norm
    have h₂ := (hg.summable hw).norm
    have h := major_sum h₁ h₂ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    have h₀ := h₁.mul_of_nonneg h₂ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    have hm := h.summable.le_tsum n (fun _ _ => tsum_nonneg fun _ =>
      mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [h.tsum_eq] at hm
    apply (norm_sum_le ..).trans
    simp_rw [norm_mul]
    apply le_trans _ (hm.trans (mul_le_mul (hf.upper hw) (hg.upper hw)
      (tsum_nonneg fun _ => norm_nonneg _) ((tsum_nonneg fun _ => norm_nonneg _).trans (hf.upper hw))))
    exact (h₀.subtype _).sum_le_tsum _ (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have ht (w : ℂ) (hw : w ∈ S) : Tendsto (fun j => F j w) atTop (𝓝 (conv (f w) (g w) n)) := by
    rw [conv_fiber]
    exact (((prod_summable (hf.summable hw) (hg.summable hw)).subtype _).hasSum).comp hT
  have hr := derivative_limit ho hz (Eventually.of_forall ha) (Eventually.of_forall hb) ht
  have h₁ : Summable (fun a : Fiber n => p a.val.1 * g z a.val.2) :=
    (prod_summable hp (hg.summable hz)).subtype _
  have h₂ : Summable (fun a : Fiber n => f z a.val.1 * q a.val.2) :=
    (prod_summable (hf.summable hz) hq).subtype _
  rw [conv_fiber p,conv_fiber _ q]
  convert ((hf.conv_diff hg ho n).differentiableAt (ho.mem_nhds hz)).hasDerivAt using 1
  refine tendsto_nhds_unique ?_ hr
  refine Tendsto.congr (f₁ := fun j => ∑ a ∈ T j, (p a.val.1*g z a.val.2 + f z a.val.1*q a.val.2))
    (fun j => ?_) ((h₁.hasSum.add h₂.hasSum).comp hT)
  exact (HasDerivAt.fun_sum (u := T j) fun a _ => (hd a.val.1).mul (he a.val.2)).deriv.symm

end Dependence
end DelayedHopf
