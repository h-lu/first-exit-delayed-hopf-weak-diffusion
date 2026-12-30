module

public import HopfSolutions.Proof.CarrierData

/-! Only the fundamental Fourier terms contribute to leading order in the two carrier cells. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Late


open DiskFlow Cells
variable {a : Data} {η χ h r C b p : ℝ} {U : Pair} {t : ℂ}
  {i : Side} {j : ℤ}

lemma side_ne (i : Side) : i.sign ≠ i.other.sign := by cases i <;> simp [Side.sign,Side.other]

lemma side_shift (hn : 0 < N a η) (hi : index a η j = i.sign) :
    j-shift a η i = off a η j := by
  have he := decomp hn j
  rw [hi] at he
  unfold shift
  exact sub_eq_of_eq_add' he.symm

lemma gap_eq (hn : 0 < N a η) (hi : index a η j = i.sign) :
    |Initial.gap a η j| = depth a η j := by
  have he := decomp hn j
  rw [hi] at he
  have hh := Initial.adjacent_peak i (mem hn j)
  rw [he] at hh
  exact hh

namespace CarrierData
variable (u : CarrierData a η χ h r C U)
include u

lemma foreign_wave (hs : strong a η r) (ht : t.re ≤ tStar a η-h)
    (hb : b ∈ Icc 0 r) (i : Side) (hj : index a η j ≠ i.sign) :
    ‖mode U i t (j-shift a η i)‖ ≤ carrierCost r C*η*W a t*E a η b j := by
  have hc := u.pos
  have hw := W_pos a t
  apply (u.bound _ ht i _).1.trans
  have hv := shifted_tail u.site u.width hb
    (show 4*r ≤ 8*r by linarith [u.width]) i hj
  have h1 := embed_pos (mul_pos zero_lt_two u.width)
  have h2 := E_pos a η b j
  exact (mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_right
    (hs.one u.small) (by positivity))) (by positivity : 0 ≤ C*W a t)).trans_eq (by unfold carrierCost; ring)

lemma leak_tri {n : ℤ} (hs : strong a η r) (ht : t.re ≤ tStar a η-h)
    (hb : b ∈ Icc 0 r) (hi : |index a η j| = 1) (hj : index a η j ≠ n)
    (i k l : Side) :
    ‖coeff (j-n*N a η) (tri U i k l t)‖ ≤
      carrierCost r C*η*(W a t)^3*E a η b j := by
  have hc := u.pos
  have hw := W_pos a t
  apply (u.cube _ ht i k l _).trans
  have hv := on_carrier u.site u.width hb
    (show 4*r ≤ 8*r by linarith [u.width]) hi hj
  have h1 := embed_pos (mul_pos zero_lt_two u.width)
  have h2 := E_pos a η b j
  exact (mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_right
    (hs.one u.small) (by positivity))) (by positivity : 0 ≤ C*(W a t)^3)).trans_eq
      (by unfold carrierCost; ring)

lemma leak (hs : strong a η r) (ht : t.re ≤ tStar a η-h)
    (hb : b ∈ Icc 0 r) (hi : index a η j = i.sign) :
    ‖Cells.react (pure a η U) t j - coeff (off a η j) (fundamental U i t)‖ ≤
      5*carrierCost r C*η*(W a t)^3*E a η b j := by
  have ht' : (conj t).re ≤ tStar a η-h := ht
  have h' : |index a η j| = 1 := hi ▸ sign_abs i
  have h1 : index a η j ≠ -i.sign := by rw [hi]; cases i <;> norm_num [Side.sign]
  have h2 : index a η j ≠ 3*i.sign := by rw [hi]; cases i <;> norm_num [Side.sign]
  have h3 : index a η j ≠ -(3*i.sign) := by rw [hi]; cases i <;> norm_num [Side.sign]
  have h₁ := u.leak_tri hs ht hb h' h1
  have h₂ := u.leak_tri hs ht hb h' h2 i i.other i
  have h₃ := u.leak_tri hs ht hb h' h3 i.other i.other.other i.other
  have h₄ := norm_add_le_of_le (norm_add_le_of_le (h₁ i.other i.other i.other)
    (h₁ i.other i.other.other i.other.other)) (h₁ i.other.other i.other.other i.other)
  rw [pure_cubic a η U i t (u.pure_sum ht) (u.pure_sum ht') j,side_shift u.site hi,
    add_assoc,add_assoc,add_sub_cancel_left]
  rw [fundamental,map_add,map_add,thirdTerm,thirdTerm,shift,
    ← neg_mul,← mul_assoc,← neg_mul]
  exact (norm_add_le_of_le h₄ (norm_add_le_of_le h₂ h₃)).trans_eq (by ring)
end CarrierData

end Late
end DelayedHopf
