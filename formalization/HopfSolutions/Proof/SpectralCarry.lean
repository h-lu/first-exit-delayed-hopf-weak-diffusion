module

public import HopfSolutions.Proof.SpectralWeight

/-! Exponential suppression of the entire first angular moment of a carried Taylor product. -/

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

lemma carry_freq (hn : 0 < N a η) (i j : ℤ) :
    freq (index a η (i+j)) ≤ 2 * (freq (index a η i)*freq (index a η j)) := by
  let k := index a η i+index a η j
  have hk : |(index a η (i+j):ℝ)-(k:ℝ)| ≤ 1 := by exact_mod_cast carry hn i j
  have hh : freq (index a η (i+j)) ≤ 1+freq k := by
    unfold freq
    linarith only [hk,abs_sub_abs_le_abs_sub (index a η (i+j):ℝ) (k:ℝ)]
  linarith only [hh,freq_one k,show freq k ≤ _ from freq_mul (index a η i) (index a η j)]

lemma carry_est (hf : Envelope a η r A f) (hg : Envelope a η r B g)
    (hn : 0 < N a η) (hb : index a η (i+j) ≠ index a η i+index a η j)
    (hs : s ∈ Icc 0 (r/4))
    {l : ℤ} (hl : |(l:ℝ)| ≤ depth a η i+depth a η j)
    (hL : 0 ≤ L) (hk : freq n ≤ L * (freq (index a η i)*freq (index a η j)))
    (X : Space) (d : ℕ) :
    Estimate (s^d) (spike n (f i*g j*charTaylor X l d))
      (L * (A*B*leak a η r*(momentMajor a η r i * momentMajor a η r j))) := by
  apply (spike_est _ _ (pow_nonneg hs.1 _)).le
  have hc := (Section.character_bound X l d hs.1).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl hs.1))
  have hs0 := hs.1
  rw [mul_add,Real.exp_add] at hc
  rw [norm_mul,norm_mul,mul_assoc,mul_assoc]
  apply (mul_le_mul hk (mul_le_mul_of_nonneg_left hc (by positivity)) (by positivity)
    ((freq_pos n).le.trans hk)).trans
  rw [mul_mul_mul_comm ‖f i‖]
  have he := mul_le_mul (hf.weight i s) (hg.weight j s) (by positivity)
    ((mul_nonneg (norm_nonneg _) (Real.exp_pos _).le).trans (hf.weight i s))
  rw [mul_mul_mul_comm A] at he
  have hd : r/2 ≤ r-s := by linarith [hs.1,hs.2]
  have hu : Real.exp (-((r-s-r/2)/2)*(N a η:ℝ)) ≤ leak a η r := by
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [hs.2])
      (by exact_mod_cast hn.le))
  have hw := he.trans (mul_le_mul_of_nonneg_left
    (Late.weight_slip hn hd hu hb) (mul_nonneg hf.pos hg.pos))
  apply (mul_le_mul_of_nonneg_left hw ((freq_pos n).le.trans hk)).trans
  have hv := mul_le_mul (weight_major hn r i) (weight_major hn r j)
    (mul_nonneg (freq_pos _).le (E_pos ..).le) (momentMajor_pos ..).le
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hv (mul_nonneg (mul_nonneg hf.pos hg.pos) (leak_pos ..).le)) hL)
  exact le_of_eq (by ring)

def carryConst (r : ℝ) := 3*momentSum r^2

lemma pair_error (hf : Envelope a η r A f) (hg : Envelope a η r B g)
    (hn : 0 < N a η) (hs : s ∈ Icc 0 (r/4)) (X : Space) (d : ℕ) (p : ℤ × ℤ) :
    Estimate (s^d) (fun n => trueTerm a η X f g d p n - formalTerm a η X f g d p n)
      (3*(A*B*leak a η r)*(momentMajor a η r p.1 * momentMajor a η r p.2)) := by
  obtain ⟨i,j⟩ := p
  by_cases hb : index a η (i+j) = index a η i+index a η j
  · simp only [same hn hb,sub_self]
    apply (zero _).le
    exact mul_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg (mul_nonneg hf.pos hg.pos) (leak_pos ..).le))
      (mul_nonneg (momentMajor_pos ..).le (momentMajor_pos ..).le)
  have ht := carry_est hf hg hn hb hs (l := off a η (i+j)) (depth_add hn i j)
    (by norm_num) (carry_freq hn i j) X d
  have hu := carry_est hf hg hn hb hs (l := off a η i+off a η j)
    (by rw [Int.cast_add]; exact abs_add_le ..) zero_le_one
    ((freq_mul (index a η i) (index a η j)).trans_eq (one_mul _).symm) X d
  exact (ht.sub hu (pow_nonneg hs.1 _)).le (by dsimp; ring_nf; exact le_rfl)


theorem alias_error (hf : Envelope a η r A f) (hg : Envelope a η r B g)
    (hn : 0 < N a η) (hr : 0 < r) (hs : s ∈ Icc 0 (r/4)) (X : Space) (d : ℕ) :
    Estimate (s^d) (lift a η X (conv f g) d - product (lift a η X f) (lift a η X g) d)
      (A*B*carryConst r * leak a η r) := by
  obtain ⟨hu,hm⟩ := moment_summable hn hr
  have hp : 0 ≤ momentMajor a η r := fun j => (momentMajor_pos ..).le
  have hh := hu.hasSum.mul hu.hasSum (hu.mul_of_nonneg hu hp hp)
  have h₁ := hf.summed hn hr
  have h₂ := hg.summed hn hr
  refine (Estimate.series
    (u := fun p n => trueTerm a η X f g d p n - formalTerm a η X f g d p n)
    (fun n => (true_sum hn h₁ h₂ X d n).sub (formal_sum hn h₁ h₂ X d n))
    (hh.mul_left (3*(A*B*leak a η r))) (pow_nonneg hs.1 _)
    (pair_error hf hg hn hs X d)).le ?_
  apply (mul_le_mul_of_nonneg_left (mul_self_le_mul_self (tsum_nonneg hp) hm)
    (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hf.pos hg.pos) (leak_pos ..).le))).trans_eq
  unfold carryConst
  ring

end Spectral
end DelayedHopf
