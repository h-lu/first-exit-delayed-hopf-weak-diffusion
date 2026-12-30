module

public import HopfSolutions.Proof.ModProduct

/-! The exponential alias bound survives the complex displacement by reserving half of the decay. -/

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
lemma pair_error (hf : Envelope a η (2*r) A f) (hg : Envelope a η (2*r) B g)
    (hz : ‖z‖ ≤ r) (hn : 0 < N a η) (hs : s ∈ Icc 0 (r/4)) (X : Space) (d : ℕ) (p : ℤ × ℤ) :
    Estimate (s^d) (fun n => actual a η z X f g d p n - formalTerm a η X (twist a η z f) (twist a η z g) d p n)
      (3*(A*B*leak a η r)*(momentMajor a η r p.1 * momentMajor a η r p.2)) := by
  obtain ⟨i,j⟩ := p
  by_cases hb : index a η (i+j) = index a η i+index a η j
  · simp only [exact_pair hn hb,sub_self]
    apply (zero _).le
    exact mul_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg (mul_nonneg hf.pos hg.pos) (leak_pos ..).le))
      (mul_nonneg (momentMajor_pos ..).le (momentMajor_pos ..).le)
  have ht := carry_est (buffer_env hf) (buffer_env hg) hn hb hs (l := off a η (i+j)) (depth_add hn i j)
    (by norm_num) (carry_freq hn i j) X d
  have hu := carry_est (twist_env hf hz) (twist_env hg hz) hn hb hs (l := off a η i+off a η j)
    (by rw [Int.cast_add]; exact abs_add_le ..) zero_le_one
    ((freq_mul (index a η i) (index a η j)).trans_eq (one_mul _).symm) X d
  have ht' : Estimate (s^d) (actual a η z X f g d (i,j))
      (2*(A*B*leak a η r*(momentMajor a η r i * momentMajor a η r j))) := by
    apply ht.mono
    intro n
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hs.1 _)
    simp only [actual,spike_at]
    split
    · simp only [buffer,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
      have hl := (phase_bound hz (off a η (i+j))).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (depth_add hn i j)
          ((norm_nonneg _).trans hz)))
      rw [mul_add,Real.exp_add] at hl
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
        (by positivity : 0 ≤ ‖f i‖*‖g j‖)).trans_eq (by ring)
    exact le_rfl
  exact (ht'.sub hu (pow_nonneg hs.1 _)).le (by dsimp; ring_nf; exact le_rfl)


theorem alias_error (hf : Envelope a η (2*r) A f) (hg : Envelope a η (2*r) B g)
    (hz : ‖z‖ ≤ r) (hn : 0 < N a η) (hr : 0 < r) (hs : s ∈ Icc 0 (r/4)) (X : Space) (d : ℕ) :
    Estimate (s^d) (lift a η X (twist a η z (conv f g)) d - product (lift a η X (twist a η z f)) (lift a η X (twist a η z g)) d)
      (A*B*carryConst r * leak a η r) := by
  obtain ⟨hu,hm⟩ := moment_summable hn hr
  have hp : 0 ≤ momentMajor a η r := fun j => (momentMajor_pos ..).le
  have hh := hu.hasSum.mul hu.hasSum (hu.mul_of_nonneg hu hp hp)
  have h₁ := hf.summed hn (by positivity)
  have h₂ := hg.summed hn (by positivity)
  refine (Estimate.series
    (u := fun p n => actual a η z X f g d p n - formalTerm a η X (twist a η z f) (twist a η z g) d p n)
    (fun n => (actual_sum hn h₁ h₂ z X d n).sub (formal_sum hn ((twist_env hf hz).summed hn hr) ((twist_env hg hz).summed hn hr) X d n))
    (hh.mul_left (3*(A*B*leak a η r))) (pow_nonneg hs.1 _)
    (Modulated.pair_error hf hg hz hn hs X d)).le ?_
  apply (mul_le_mul_of_nonneg_left (mul_self_le_mul_self (tsum_nonneg hp) hm)
    (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hf.pos hg.pos) (leak_pos ..).le))).trans_eq
  unfold carryConst
  ring

end Modulated
end DelayedHopf
