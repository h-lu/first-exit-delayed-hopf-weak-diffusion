module

public import HopfSolutions.Proof.CoarseSource

/-! Leakage across different cells is exponentially small in the odd lattice size. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Late


open Initial Cells
variable {a : Data} {η r p b x : ℝ} {n m j : ℤ} {d : ℕ}

def strong (a : Data) (η r : ℝ) := Real.exp (-r*(N a η:ℝ)) ≤ η^(order a+4)

lemma eventually_strong (ha : a.Valid) (hr : 0 < r) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), strong a η r := exp_N ha hr _

lemma strong.at_most (hs : strong a η r) (he : η ∈ Ioc 0 1)
    (hd : d ≤ order a+4) : Real.exp (-r*(N a η:ℝ)) ≤ η^d :=
  LE.le.trans hs (pow_le_pow_of_le_one he.1.le he.2 hd)

lemma strong.one (hs : strong a η r) (he : η ∈ Ioc 0 1) :
    Real.exp (-r*(N a η:ℝ)) ≤ η := by
  simpa only [pow_one] using hs.at_most he (show 1 ≤ order a+4 by omega)

lemma strong.floor (hs : strong a η r) (ha : a.Valid) (he : η ∈ Ioc 0 1)
    {B e : ℝ} {t : ℂ} (ht : t ∈ region a η B e) :
    Real.exp (-r*(N a η:ℝ)) ≤ η^4 * DiskFlow.W a t := by
  rw [mul_comm (η^4)]
  unfold strong at hs
  rw [pow_add] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right (W_floor ha he ht) (by positivity))

lemma decay_mono (hp : b ≤ p) (j : ℤ) : decay p j ≤ decay b j :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hp) (abs_nonneg _))

lemma tail_in_E (hr : 0 < r) (hb : b ∈ Icc 0 r)
    (hp : 4*r ≤ p) (hx : (N a η:ℝ) ≤ 2*x)
    (hd : depth a η j ≤ x) (hz : Cells.radius a η j ≤ 2*(1+x)) :
    Real.exp (-p*x) ≤ Real.exp (-r*(N a η:ℝ)) * (embed (2*r) * E a η b j) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (exp_in_E (mul_pos zero_lt_two hr)
    ⟨hb.1,by linarith [hb.2]⟩ hd hz) (Real.exp_pos _).le)
  rw [← Real.exp_add,Real.exp_le_exp]
  have hu := (depth_nonneg ..).trans hd
  linarith only [mul_le_mul_of_nonneg_left hx hr.le,mul_le_mul_of_nonneg_right hp hu]

lemma shift_in_E (hn : 0 < N a η) (hr : 0 < r) (hb : b ∈ Icc 0 r)
    (hp : 2*r ≤ p) (j : ℤ) : Real.exp (-p*|Initial.gap a η j|) ≤ embed (2*r) * E a η b j := by
  obtain ⟨hd,hz⟩ := radius_peak hn j
  apply le_trans _ (exp_in_E (mul_pos zero_lt_two hr) ⟨hb.1,by linarith [hb.2]⟩ hd hz)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hp) (abs_nonneg _))

lemma away (_hn : 0 < N a η) (hm : m ∉ offsets a η) :
    (N a η:ℝ) ≤ 2*|(m:ℝ)| := by
  rw [Band.mem_offsets,not_lt] at hm
  exact_mod_cast hm

lemma off_peak (hn : 0 < N a η) (hj : |index a η j| ≠ 1) :
    (N a η:ℝ) ≤ 2*|Initial.gap a η j| := by
  have hm : |j|-N a η ∉ offsets a η := by
    intro h
    have he := index_at h 1
    rw [one_mul,add_sub_cancel] at he
    rcases le_total 0 j with hz|hz
    · rw [abs_of_nonneg hz] at he
      simp [he] at hj
    rw [abs_of_nonpos hz,idx_neg hn] at he
    rw [← abs_neg,he,abs_one] at hj
    contradiction
  simpa only [Int.cast_sub,Int.cast_abs,Initial.gap] using away hn hm

lemma leak_peak (hn : 0 < N a η) (hr : 0 < r) (hb : b ∈ Icc 0 r)
    (hp : 4*r ≤ p) (hj : |index a η j| ≠ 1) :
    Real.exp (-p*|Initial.gap a η j|) ≤ Real.exp (-r*(N a η:ℝ)) * (embed (2*r) * E a η b j) :=
  tail_in_E hr hb hp (off_peak hn hj) (radius_peak hn j).1 (radius_peak hn j).2

lemma carrier_low (hn : 0 < N a η) (hr : 0 < r) (hb : b ∈ Icc 0 r)
    (hp : 4*r ≤ a.σ/2) (hj : index a η j ≠ 0) :
    lowWeight a j ≤ Real.exp (-r*(N a η:ℝ)) * (embed (2*r) * E a η b j) := by
  apply (low_decay ..).trans
  have hx : j ∉ offsets a η := fun h => hj (by simpa using index_at h 0)
  exact tail_in_E hr hb hp (away hn hx) (depth_zero hn _) (radius_center hn _)


lemma sign_abs (i : Side) : |i.sign| = 1 := by cases i <;> simp [Side.sign]

lemma sign_exists (h : |n| = 1) : ∃ i : Side, n = i.sign := by
  rcases le_total 0 n with hn|hn
  · rw [abs_of_nonneg hn] at h
    exact ⟨.plus,h⟩
  rw [abs_of_nonpos hn] at h
  exact ⟨.minus,by rw [Side.sign]; omega⟩

lemma detune_le (hn : 0 < N a η) (i : Side) (j : ℤ) :
    |Initial.gap a η j| ≤ |((j-i.sign*N a η:ℤ):ℝ)| := by
  have h := abs_abs_sub_abs_le_abs_sub (j:ℝ) ((i.sign*N a η:ℤ):ℝ)
  rw [← Int.cast_sub,← Int.cast_abs,← Int.cast_abs,abs_mul,sign_abs,one_mul,
    abs_of_pos hn,Int.cast_abs] at h
  exact h

lemma foreign (hn : 0 < N a η) (hj : index a η j ≠ n) :
    (N a η:ℝ) ≤ 2*|((j-n*N a η:ℤ):ℝ)| := by
  apply away hn
  exact fun h => hj (by simpa using index_at h n)

lemma shifted (hn : 0 < N a η) (hr : 0 < r) (hb : b ∈ Icc 0 r)
    (hp : 2*r ≤ p) (i : Side) (j : ℤ) :
    decay p (j-i.sign*N a η) ≤ embed (2*r) * E a η b j :=
  (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (detune_le hn i j)
    (neg_nonpos.mpr ((by positivity : 0 < 2*r).le.trans hp)))).trans (shift_in_E hn hr hb hp j)

lemma shifted_tail (hn : 0 < N a η) (hr : 0 < r) (hb : b ∈ Icc 0 r)
    (hp : 4*r ≤ p) (i : Side) (hj : index a η j ≠ i.sign) :
    decay p (j-i.sign*N a η) ≤ Real.exp (-r*(N a η:ℝ)) * (embed (2*r) * E a η b j) :=
  tail_in_E hr hb hp (foreign hn hj) ((radius_peak hn j).1.trans (detune_le hn i j))
    ((radius_peak hn j).2.trans (by linarith [detune_le hn i j]))

lemma on_carrier (hn : 0 < N a η) (hr : 0 < r) (hb : b ∈ Icc 0 r)
    (hp : 4*r ≤ p) (hi : |index a η j| = 1) (hj : index a η j ≠ n) :
    decay p (j-n*N a η) ≤ Real.exp (-r*(N a η:ℝ)) * (embed (2*r) * E a η b j) := by
  have hd : depth a η j ≤ |((j-n*N a η:ℤ):ℝ)| := by simpa using depth_min hn n (j-n*N a η)
  apply tail_in_E hr hb hp (foreign hn hj) hd
  rw [Cells.radius,← Int.cast_abs,hi,Int.cast_one]
  linarith [depth_nonneg a η j]

end Late
end DelayedHopf
