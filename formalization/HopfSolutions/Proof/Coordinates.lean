module

public import HopfSolutions.Proof.BandIndices

/-! Balanced quotient and remainder for the physical Fourier partition with the prescribed odd N. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Cells


variable {a : Data} {η : ℝ} {m : ℤ}
open Band

def index (a : Data) (η : ℝ) (j : ℤ) := j.bdiv (N a η).toNat
def off (a : Data) (η : ℝ) (j : ℤ) := j.bmod (N a η).toNat
def coord (a : Data) (η : ℝ) (j : ℤ) := (index a η j,off a η j)

lemma decomp (hn : 0 < N a η) (j : ℤ) : index a η j * N a η + off a η j = j := by
  simpa only [Int.toNat_of_nonneg hn.le] using! Int.bdiv_add_bmod' j (N a η).toNat

lemma inj (hn : 0 < N a η) : Function.Injective (coord a η) := by
  intro i j h
  obtain ⟨hi,hj⟩ := Prod.mk.inj h
  exact (decomp hn i).symm.trans ((congrArg₂ (·+·) (congrArg (· * N a η) hi) hj).trans
    (decomp hn j))

lemma mem (hn : 0 < N a η) (j : ℤ) : off a η j ∈ offsets a η := by
  have hp : 0 < (N a η).toNat := by omega
  have hl := Int.le_bmod (x := j) hp
  have hh := Int.bmod_le (x := j) hp
  obtain ⟨k,hk⟩ := N_odd a η
  rw [offsets,Finset.mem_Icc,off]
  constructor <;> omega

lemma off_at (hm : m ∈ offsets a η) (n : ℤ) : off a η (n*N a η+m) = m := by
  have ho := mem_offsets.mp hm
  have h₁ := le_abs_self m
  have h₂ := neg_le_abs m
  have ht : N a η = ((N a η).toNat:ℤ) := by omega
  unfold off
  conv_lhs => arg 1; rw [ht]
  rw [Int.mul_add_bmod_self_right]
  exact Int.bmod_eq_of_le_mul_two (by omega) (by omega)

lemma index_at (hm : m ∈ offsets a η) (n : ℤ) : index a η (n*N a η+m) = n := by
  have hn : 0 < N a η := lt_of_le_of_lt (by positivity) (mem_offsets.mp hm)
  have h := decomp hn (n*N a η+m)
  rw [off_at hm] at h
  exact mul_right_cancel₀ hn.ne' (add_right_cancel h)

lemma offset_min (hn : 0 < N a η) (n j : ℤ) : |off a η (n*N a η+j)| ≤ |j| := by
  by_cases hj : j ∈ offsets a η
  · rw [off_at hj]
  · have hh := mem_offsets.mp (mem hn (n*N a η+j))
    rw [mem_offsets] at hj
    omega

def depth (a : Data) (η : ℝ) (j : ℤ) := |(off a η j:ℝ)|

lemma depth_nonneg (a : Data) (η : ℝ) (j : ℤ) : 0 ≤ depth a η j := abs_nonneg _

lemma depth_at (hm : m ∈ offsets a η) (n : ℤ) :
    depth a η (n*N a η+m) = |(m:ℝ)| := by rw [depth,off_at hm]

lemma depth_min (hn : 0 < N a η) (n j : ℤ) : depth a η (n*N a η+j) ≤ |(j:ℝ)| := by
  unfold depth
  exact_mod_cast offset_min hn n j

lemma depth_zero (hn : 0 < N a η) (j : ℤ) : depth a η j ≤ |(j:ℝ)| :=
  by simpa using depth_min hn 0 j

lemma depth_neg (hn : 0 < N a η) (j : ℤ) : depth a η (-j) = depth a η j := by
  have ht : -off a η j ∈ offsets a η := by
    rw [mem_offsets,abs_neg]
    exact mem_offsets.mp (mem hn j)
  have hh : -j = -index a η j*N a η + -off a η j := by
    rw [neg_mul,← neg_add,decomp hn]
  rw [hh,depth_at ht,Int.cast_neg,abs_neg]
  rfl

lemma depth_add (hn : 0 < N a η) (i j : ℤ) :
    depth a η (i+j) ≤ depth a η i + depth a η j := by
  have hi : i+j = (index a η i+index a η j)*N a η + (off a η i + off a η j) := by
    rw [add_mul,add_add_add_comm,decomp hn,decomp hn]
  rw [hi]
  apply (depth_min hn ..).trans
  rw [Int.cast_add]
  exact abs_add_le _ _

end Cells
end DelayedHopf
