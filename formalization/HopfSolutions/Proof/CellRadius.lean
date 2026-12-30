module

public import HopfSolutions.Proof.Coordinates
public import HopfSolutions.Proof.BeamPhase

/-! Frequency radii controlling the polynomial part of the envelope uniformly in the number of offsets. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Cells


variable {a : Data} {η : ℝ} {m : ℤ}

lemma idx_min (hn : 0 < N a η) (n j : ℤ) :
    |index a η (n*N a η+j)-n| ≤ |j| := by
  let i := n*N a η+j
  let k := index a η i-n
  have hi : k*N a η = j-off a η i := by
    have hh := decomp hn i
    unfold k i at *
    linarith
  have hp := Band.mem_offsets.mp (mem hn i)
  have hu : |k| * N a η ≤ |j| + |off a η i| := by
    have ht := abs_add_le j (-off a η i)
    rw [abs_neg,← sub_eq_add_neg,← hi,abs_mul,abs_of_pos hn] at ht
    exact ht
  change |k| ≤ |j|
  by_contra! h
  have hv := mul_le_mul_of_nonneg_right (Int.add_one_le_iff.mpr h) hn.le
  have hj := le_mul_of_one_le_right (abs_nonneg j) (show 1 ≤ N a η by omega)
  linarith

lemma idx_zero (hn : 0 < N a η) (j : ℤ) : |(index a η j:ℝ)| ≤ |(j:ℝ)| := by
  exact_mod_cast (by simpa using idx_min hn 0 j : |index a η j| ≤ |j|)

lemma idx_neg (hn : 0 < N a η) (j : ℤ) : index a η (-j) = -index a η j := by
  have ht : -off a η j ∈ offsets a η := by
    rw [Band.mem_offsets,abs_neg]
    exact Band.mem_offsets.mp (mem hn j)
  rw [show -j = -index a η j*N a η + -off a η j by rw [neg_mul,← neg_add,decomp hn]]
  exact index_at ht _

lemma carry (hn : 0 < N a η) (i j : ℤ) :
    |index a η (i+j) - (index a η i + index a η j)| ≤ 1 := by
  let k := index a η (i+j) - (index a η i + index a η j)
  have hi : k*N a η = off a η i+off a η j-off a η (i+j) := by
    unfold k
    linarith only [decomp hn i,decomp hn j,decomp hn (i+j)]
  have hu : |k| * N a η ≤ |off a η i| + |off a η j| + |off a η (i+j)| := by
    rw [← abs_of_pos hn]
    rw [← abs_mul,hi,sub_eq_add_neg,← abs_neg (off a η (i+j))]
    exact (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
  change |k| ≤ 1
  by_contra! h
  have hv := mul_le_mul_of_nonneg_right (Int.add_one_le_iff.mpr h) hn.le
  linarith only [hv,hu,Band.mem_offsets.mp (mem hn i),Band.mem_offsets.mp (mem hn j),
    Band.mem_offsets.mp (mem hn (i+j)),hn]

def radius (a : Data) (η : ℝ) (j : ℤ) := 1+|(index a η j:ℝ)|+depth a η j

lemma one_radius (a : Data) (η : ℝ) (j : ℤ) : 1 ≤ radius a η j := by
  unfold radius
  linarith only [abs_nonneg (index a η j:ℝ),depth_nonneg a η j]

lemma radius_pos (a : Data) (η : ℝ) (j : ℤ) : 0 < radius a η j :=
  zero_lt_one.trans_le (one_radius ..)

lemma radius_at (hm : m ∈ offsets a η) (n : ℤ) :
    radius a η (n*N a η+m) = 1+|(n:ℝ)|+|(m:ℝ)| := by
  rw [radius,depth_at hm,index_at hm]

lemma radius_neg (hn : 0 < N a η) (j : ℤ) : radius a η (-j) = radius a η j := by
  rw [radius,radius,depth_neg hn,idx_neg hn,Int.cast_neg,abs_neg]

lemma radius_add (hn : 0 < N a η) (i j : ℤ) :
    radius a η (i+j) ≤ radius a η i + radius a η j := by
  have ht : |(index a η (i+j):ℝ)-((index a η i:ℝ)+index a η j)| ≤ 1 := by
    exact_mod_cast carry hn i j
  have hi := abs_sub_le (index a η (i+j):ℝ) ((index a η i:ℝ)+index a η j) 0
  rw [sub_zero,sub_zero] at hi
  unfold radius
  linarith only [ht,hi,abs_add_le (index a η i:ℝ) (index a η j),depth_add hn i j]

lemma radius_center (hn : 0 < N a η) (j : ℤ) :
    radius a η j ≤ 2*(1+|(j:ℝ)|) := by
  unfold radius
  linarith only [idx_zero hn j,depth_zero hn j]

lemma radius_peak (hn : 0 < N a η) (j : ℤ) :
    depth a η j ≤ |Initial.gap a η j| ∧ radius a η j ≤ 2*(1+|Initial.gap a η j|) := by
  have ht : depth a η |j| = depth a η j ∧ radius a η |j| = radius a η j := by
    rcases le_total 0 j with h|h
    · simp [abs_of_nonneg h]
    · rw [abs_of_nonpos h,depth_neg hn,radius_neg hn]; exact ⟨rfl,rfl⟩
  have hd := depth_min hn 1 (|j|-N a η)
  have hi := idx_min hn 1 (|j|-N a η)
  rw [one_mul,add_sub_cancel,Int.cast_sub,Int.cast_abs] at hd
  rw [one_mul,add_sub_cancel] at hi
  have hh : |(index a η |j|:ℝ)-1| ≤ |Initial.gap a η j| := by
    unfold Initial.gap
    exact_mod_cast hi
  have hk := abs_sub_le (index a η |j|:ℝ) 1 0
  rw [sub_zero,sub_zero,abs_one] at hk
  rw [← ht.1,← ht.2,radius]
  change depth a η |j| ≤ |Initial.gap a η j| at hd
  exact ⟨hd,by linarith only [hd,hh,hk]⟩

end Cells
end DelayedHopf
