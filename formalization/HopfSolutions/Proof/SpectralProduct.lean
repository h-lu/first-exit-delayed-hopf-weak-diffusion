module

public import HopfSolutions.Proof.SpectralAtom

/-! The two expansions of a product on the same pair of physical frequencies. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Spectral

open Tracks Cells Wiener

variable {a : Data} {η r s t b A B C D R L : ℝ} {f g u v : ℤ → ℂ} {p q : ℤ → ℝ}
variable {X : Space} {i j n : ℤ} {m k d : ℕ} {w z : ℂ} {F : Trace}
variable {u₁ u₂ : Modes} {P Q : ℤ → Modes}

open Arc

def trueTerm (a : Data) (η : ℝ) (X : Space) (f g : ℤ → ℂ) (d : ℕ) (p : ℤ × ℤ) :=
  spike (index a η (p.1+p.2))
    (f p.1*g p.2*charTaylor X (off a η (p.1+p.2)) d)

def formalTerm (a : Data) (η : ℝ) (X : Space) (f g : ℤ → ℂ) (d : ℕ) (p : ℤ × ℤ) :=
  spike (index a η p.1+index a η p.2)
    (f p.1*g p.2*charTaylor X (off a η p.1+off a η p.2) d)

def product (u v : ℕ → ℤ → ℂ) (d : ℕ) :=
  ∑ k ∈ Finset.range (d+1), conv (u k) (v (d-k))

lemma true_sum (hn : 0 < N a η) (hf : Summable f) (hg : Summable g)
    (X : Space) (d : ℕ) (n : ℤ) :
    HasSum (fun p => trueTerm a η X f g d p n) (lift a η X (conv f g) d n) := by
  let C := ∑ i ∈ offsets a η, ‖charTaylor X i d‖
  have hh := prod_summable hf hg
  have hs : Summable (fun p => trueTerm a η X f g d p n) := by
    apply Summable.of_norm_bounded (hh.norm.mul_right C)
    intro p
    apply (Arc.coord _ n).trans
    rw [trueTerm,spike_norm,norm_mul]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun i => ‖charTaylor X i d‖) (fun _ _ => norm_nonneg _)
        (mem hn _)) (norm_nonneg _)
  apply hs.hasSum_iff.mpr
  refine (hs.hasSum.tsum_fiberwise total).unique ?_
  apply (pieceSum hn X (conv f g) d n).congr_fun
  intro j
  have ht : HasSum (fun p : Fiber j => f p.val.1 * g p.val.2) (conv f g j) := by
    rw [conv_fiber]
    exact (hh.subtype _).hasSum
  let v := charTaylor X (off a η j) d
  have hw := (atMode n).hasSum ((ht.mul_right v).smul_const (atom (index a η j)))
  exact (hw.congr_fun (fun p => by rw [trueTerm,fiber_sum p]; rfl)).tsum_eq

lemma formal_split (a : Data) (η : ℝ) (X : Space) (f g : ℤ → ℂ) (d : ℕ) (p : ℤ × ℤ) :
    formalTerm a η X f g d p = ∑ k ∈ Finset.range (d+1),
      Arc.mul (piece a η X f k p.1) (piece a η X g (d-k) p.2) := by
  unfold formalTerm
  rw [char_add,Finset.mul_sum,spike,Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [piece,piece,spike_mul,spike]
  congr 1
  ring

lemma formal_sum (hn : 0 < N a η) (hf : Summable f) (hg : Summable g)
    (X : Space) (d : ℕ) (n : ℤ) :
    HasSum (fun p => formalTerm a η X f g d p n)
      (product (lift a η X f) (lift a η X g) d n) := by
  simp only [product,Finset.sum_apply,formal_split,← atMode_apply,map_sum]
  apply hasSum_sum
  intro k _
  obtain ⟨u,hu,eu⟩ := pieceMode hn hf X k
  obtain ⟨v,hv,ev⟩ := pieceMode hn hg X (d-k)
  rw [← eu,← ev]
  exact (atMode n).hasSum (paired hu hv (pieceNorm hn hf X _) (pieceNorm hn hg X _))

lemma same (hn : 0 < N a η) (h : index a η (i+j) = index a η i + index a η j)
    (X : Space) (f g : ℤ → ℂ) (d : ℕ) :
    trueTerm a η X f g d (i,j) = formalTerm a η X f g d (i,j) := by
  have ho : off a η (i+j) = off a η i+off a η j := by
    have ht := decomp hn (i+j)
    rw [h,add_mul] at ht
    linarith only [ht,decomp hn i,decomp hn j]
  simp only [trueTerm,formalTerm,h,ho]

end Spectral
end DelayedHopf
