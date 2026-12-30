module

public import HopfSolutions.Proof.SpectralBudget

/-! Atomic expansion in the existing convolution algebra, before and after the change to balanced cells. -/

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

def spike (i : ℤ) (z : ℂ) : Modes := z • atom i

lemma spike_at (i : ℤ) (z : ℂ) (n : ℤ) :
    spike i z n = if n = i then z else 0 := by simp [spike,atom_apply]

lemma spike_norm (i : ℤ) (z : ℂ) : ‖spike i z‖ = ‖z‖ := by
  rw [spike,norm_smul,atom_norm,mul_one]

lemma spike_mul (i j : ℤ) (z w : ℂ) :
    Arc.mul (spike i z) (spike j w) = spike (i+j) (z*w) := by
  rw [spike,spike,spike,map_smul _ z,_root_.smul_apply,map_smul,atom_mul,mul_smul]

lemma spike_est (i : ℤ) (z : ℂ) (hs : 0 ≤ s) :
    Estimate s (spike i z) (freq i * ‖z‖ * s) := by
  intro T
  by_cases h : i ∈ T
  · rw [Finset.sum_eq_single_of_mem i h (fun b _ hb => by simp [spike_at,hb])]
    simp [spike_at]
  rw [Finset.sum_eq_zero (fun b hb => by simp [spike_at,ne_of_mem_of_not_mem hb h])]
  exact mul_nonneg (mul_nonneg (freq_pos i).le (norm_nonneg _)) hs

lemma paired (hp : HasSum P u₁) (hq : HasSum Q u₂)
    (hp' : Summable (fun j => ‖P j‖)) (hq' : Summable (fun j => ‖Q j‖)) :
    HasSum (fun p : ℤ × ℤ => Arc.mul (P p.1) (Q p.2)) (Arc.mul u₁ u₂) := by
  have ht : Summable (fun p : ℤ × ℤ => Arc.mul (P p.1) (Q p.2)) :=
    .of_norm_bounded (hp'.mul_of_nonneg hq' (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
      (fun p => Arc.mul_norm ..)
  rw [ht.hasSum_iff]
  rw [ht.tsum_prod]
  simp_rw [fun i => ((Arc.mul (P i)).hasSum hq).tsum_eq]
  exact (Arc.mul.flip u₂).hasSum hp |>.tsum_eq

lemma char_add (X : Space) (i j : ℤ) (d : ℕ) :
    charTaylor X (i+j) d = ∑ k ∈ Finset.range (d+1),
      charTaylor X i k * charTaylor X j (d-k) := by
  simp only [charTaylor,fourier_add,Int.cast_add,mul_add Complex.I,add_pow,
    Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [Nat.cast_choose ℂ (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
  have hh : (d.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
  field_simp


def lift (a : Data) (η : ℝ) (X : Space) (f : ℤ → ℂ) (d : ℕ) (n : ℤ) : ℂ :=
  ∑ j ∈ offsets a η, f (n*N a η+j) * charTaylor X j d

def piece (a : Data) (η : ℝ) (X : Space) (f : ℤ → ℂ) (d : ℕ) (j : ℤ) :=
  spike (index a η j) (f j * charTaylor X (off a η j) d)

lemma pieceSum (hn : 0 < N a η) (X : Space) (f : ℤ → ℂ) (d : ℕ) (n : ℤ) :
    HasSum (fun j => piece a η X f d j n) (lift a η X f d n) := by
  let S := (offsets a η).image (fun j => n*N a η+j)
  have ht : ∀ j ∉ S, piece a η X f d j n = 0 := by
    intro j hj
    rw [piece,spike_at,ite_eq_right]
    intro hh
    exact hj (Finset.mem_image.mpr ⟨_,mem hn j,hh.symm ▸ decomp hn j⟩)
  convert (show HasSum (fun j => piece a η X f d j n) (∑ j ∈ S, piece a η X f d j n) from
    hasSum_sum_of_ne_finset_zero ht) using 1
  unfold S
  rw [Finset.sum_image (fun _ _ _ _ h => add_left_cancel h)]
  exact Finset.sum_congr rfl fun j hj => by rw [piece,spike_at,index_at hj,off_at hj,ite_eq_left rfl]

lemma pieceNorm (hn : 0 < N a η) (hf : Summable f) (X : Space) (d : ℕ) :
    Summable (fun j => ‖piece a η X f d j‖) := by
  let C := ∑ i ∈ offsets a η, ‖charTaylor X i d‖
  apply (hf.norm.mul_right C).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro j
  rw [piece,spike_norm,norm_mul]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun i => ‖charTaylor X i d‖) (fun _ _ => norm_nonneg _) (mem hn j))
    (norm_nonneg _)

lemma pieceMode (hn : 0 < N a η) (hf : Summable f) (X : Space) (d : ℕ) :
    ∃ u : Modes, HasSum (piece a η X f d) u ∧ (u : ℤ → ℂ) = lift a η X f d := by
  have hs := (Summable.of_norm (pieceNorm hn hf X d)).hasSum
  exact ⟨_,hs,funext fun n => ((atMode n).hasSum hs).unique (pieceSum hn ..)⟩

end Spectral
end DelayedHopf
