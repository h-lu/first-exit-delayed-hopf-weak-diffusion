module

public import HopfSolutions.Proof.ModWeight

/-! The carried product and the uncarried product as sums indexed by physical frequency pairs. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Modulated

open Tracks Cells Wiener Spectral
variable {a : Data} {η r s b A B C D R L χ χ₀ K : ℝ} {f g u v : ℤ → ℂ} {p q : ℤ → ℝ}
variable {X : Space} {i j l n : ℤ} {m k d : ℕ} {w z t e : ℂ} {F : Trace}
variable {U V : ℂ → Jet} {i₀ : Channel} {x y : ℝ}
open Arc

def actual (a : Data) (η : ℝ) (z : ℂ) (X : Space) (f g : ℤ → ℂ) (d : ℕ) (p : ℤ × ℤ) :=
  spike (index a η (p.1+p.2))
    (f p.1*g p.2*(phase z (off a η (p.1+p.2))*charTaylor X (off a η (p.1+p.2)) d))

lemma actual_sum (hn : 0 < N a η) (hf : Summable f) (hg : Summable g)
    (z : ℂ) (X : Space) (d : ℕ) (n : ℤ) :
    HasSum (fun p => actual a η z X f g d p n) (lift a η X (twist a η z (conv f g)) d n) := by
  let C := ∑ i ∈ offsets a η, ‖phase z i * charTaylor X i d‖
  have hh := prod_summable hf hg
  have hs : Summable (fun p => actual a η z X f g d p n) := by
    apply Summable.of_norm_bounded (hh.norm.mul_right C)
    intro p
    apply (Arc.coord _ n).trans
    rw [actual,spike_norm,norm_mul]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun i => ‖phase z i * charTaylor X i d‖) (fun _ _ => norm_nonneg _)
        (mem hn _)) (norm_nonneg _)
  apply hs.hasSum_iff.mpr
  refine (hs.hasSum.tsum_fiberwise total).unique ?_
  apply (pieceSum hn X (twist a η z (conv f g)) d n).congr_fun
  intro j
  have ht : HasSum (fun p : Fiber j => f p.val.1 * g p.val.2) (conv f g j) := by
    rw [conv_fiber]
    exact (hh.subtype _).hasSum
  let v := phase z (off a η j)*charTaylor X (off a η j) d
  have hw := (atMode n).hasSum ((ht.mul_right v).smul_const (atom (index a η j)))
  refine (hw.congr_fun (fun p => by rw [actual,fiber_sum p]; rfl)).tsum_eq.trans ?_
  simp only [piece,spike,twist,v,mul_assoc]
  rfl



lemma exact_pair (hn : 0 < N a η) (h : index a η (i+j) = index a η i + index a η j)
    (z : ℂ) (X : Space) (f g : ℤ → ℂ) (d : ℕ) :
    actual a η z X f g d (i,j) = formalTerm a η X (twist a η z f) (twist a η z g) d (i,j) := by
  have ho : off a η (i+j) = off a η i+off a η j := by
    have ht := decomp hn (i+j)
    rw [h,add_mul] at ht
    linarith only [ht,decomp hn i,decomp hn j]
  simp only [actual,formalTerm,h,ho,twist,phase_add]
  congr 1
  ring

end Modulated
end DelayedHopf
