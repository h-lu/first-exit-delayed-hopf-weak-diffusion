module

public import HopfSolutions.Proof.DependTangent

/-! Leibniz rule for the displacement derivative of a Fourier–Taylor product. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Recenter

open Tracks Spectral Passage Growth Dependence
variable {a : Data} {b : Setup} {η χ χ₀ δ γ ε A B C D K M L H R r s t x y k : ℝ}
variable {ξ z w c : ℂ} {m d j : ℕ} {i : Channel} {n : ℤ} {X : Space} {F : Frame}
variable {P Q J V : Jet} {U W : ℂ → Jet} {I : Set ℝ} {S : Set ℂ} {G : Trace}
variable {p q l : ℕ → ℤ → ℂ} {f g : ℕ → ℂ}

open Wiener

def ds (p : ℕ → ℤ → ℂ) (d : ℕ) := ((d:ℂ)+1) • p (d+1)

lemma ds_sum (hp : ∀ d, Summable (p d)) (d : ℕ) :
    Summable (ds p d) := (hp (d+1)).mul_left _

lemma ds_product (hp : ∀ d, Summable (p d)) (hq : ∀ d, Summable (q d)) :
    ds (product p q) = product (ds p) q + product p (ds q) := by
  funext d
  let u (j : ℕ) := conv (p j) (q (d+1-j))
  have he : ds (product p q) d = (∑ j ∈ Finset.range (d+1+1), (j:ℂ) • u j) +
      ∑ j ∈ Finset.range (d+1+1), ((d+1-j:ℕ):ℂ) • u j := by
    rw [ds,product,Finset.smul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [← add_smul,Nat.cast_sub hj',Nat.cast_add,Nat.cast_one,add_sub_cancel]
  rw [he,Finset.sum_range_succ' (fun j => (j:ℂ) • u j),
    Finset.sum_range_succ (fun j => ((d+1-j:ℕ):ℂ) • u j)]
  simp only [Nat.cast_zero,zero_smul,add_zero,Nat.sub_self,Pi.add_apply]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    simp only [ds,u,conv_smul1 (hp _) (hq _),Nat.cast_succ,Nat.add_sub_add_right]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [show d+1-j=d-j+1 by omega]
  simp only [ds,u,conv_smul2 (hp _) (hq _),Nat.cast_succ,show d+1-j=d-j+1 by omega]

lemma product_add (hp : ∀ d, Summable (p d)) (hq : ∀ d, Summable (q d))
    (hl : ∀ d, Summable (l d)) :
    product p (q+l) = product p q + product p l := by
  funext d
  have hs (d : ℕ) : Summable ((q+l) d) := (hq d).add (hl d)
  rw [Pi.add_apply,← sub_eq_iff_eq_add,product_diff hp hs hl,add_sub_cancel_right]

end Recenter
end DelayedHopf
