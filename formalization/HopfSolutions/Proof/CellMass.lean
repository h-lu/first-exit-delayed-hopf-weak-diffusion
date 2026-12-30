module

public import HopfSolutions.Proof.CellRadius
public import Mathlib.Analysis.PSeries

/-! A summable algebraic weight with mass independent of the carrier index. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Cells


variable {a : Data} {η : ℝ}

def sqTail (j : ℤ) : ℝ := 1/(1+|(j:ℝ)|)^2
def totalMass := ∑' j : ℤ, sqTail j

lemma sqTail_pos (j : ℤ) : 0 < sqTail j := by unfold sqTail; positivity

lemma sqTail_sum : Summable sqTail := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1<2))
  apply Summable.of_nat_of_neg <;>
    simpa [sqTail,add_comm,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using h

lemma totalMass_pos : 0 < totalMass :=
  sqTail_sum.tsum_pos (fun j => (sqTail_pos j).le) 0 (sqTail_pos _)

def tail2 (p : ℤ × ℤ) := sqTail p.1 * sqTail p.2

lemma tail2_pos (p : ℤ × ℤ) : 0 < tail2 p := mul_pos (sqTail_pos _) (sqTail_pos _)

lemma tail2_sum : HasSum tail2 (totalMass ^ 2) := by
  rw [sq]
  have h : 0 ≤ sqTail := fun j => (sqTail_pos j).le
  exact sqTail_sum.hasSum.mul sqTail_sum.hasSum (sqTail_sum.mul_of_nonneg sqTail_sum h h)

def bare (a : Data) (η : ℝ) (j : ℤ) := 1/radius a η j^4

lemma bare_pos (a : Data) (η : ℝ) (j : ℤ) : 0 < bare a η j := by
  have := radius_pos a η j
  unfold bare; positivity

lemma bare_le (a : Data) (η : ℝ) (j : ℤ) : bare a η j ≤ tail2 (coord a η j) := by
  simp only [bare,tail2,coord,sqTail,one_div,← mul_inv]
  rw [show radius a η j ^ 4 = radius a η j ^ 2 * radius a η j ^ 2 by ring]
  apply inv_anti₀ (by positivity)
  ·
    unfold radius depth
    gcongr ?_ ^ 2 * ?_ ^ 2
    · exact le_add_of_nonneg_right (abs_nonneg _)
    · linarith only [abs_nonneg (index a η j:ℝ)]

lemma bare_sum (hn : 0 < N a η) : Summable (bare a η) :=
  (tail2_sum.summable.comp_injective (inj hn)).of_nonneg_of_le (fun j => (bare_pos a η j).le)
    (bare_le a η)

lemma bare_mass (hn : 0 < N a η) : (∑' j, bare a η j) ≤ totalMass ^ 2 :=
  (Summable.tsum_le_tsum_of_inj (f := bare a η) (g := tail2)
    (coord a η) (inj hn) (fun p _ => (tail2_pos p).le) (bare_le a η) (bare_sum hn)
    tail2_sum.summable).trans_eq tail2_sum.tsum_eq

lemma prod_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {z : ℝ} (hz : 0 < z)
    (h : z ≤ x+y) {d : ℕ} (hd : d ≤ 4) :
    (1/x^d)*(1/y^d) ≤ 16*(1/z^d)*(1/x^d+1/y^d) := by
  have hi : z^d ≤ 16*(y^d+x^d) := by
    have hu := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hd
    rcases le_total x y with hl|hl
    · apply (pow_le_pow_left₀ hz.le (by linarith : z ≤ 2*y) d).trans
      rw [mul_pow]
      exact mul_le_mul (by norm_num at hu; exact hu)
        (le_add_of_nonneg_right (by positivity)) (by positivity) (by norm_num)
    · apply (pow_le_pow_left₀ hz.le (by linarith : z ≤ 2*x) d).trans
      rw [mul_pow]
      exact mul_le_mul (by norm_num at hu; exact hu)
        (le_add_of_nonneg_left (by positivity)) (by positivity) (by norm_num)
  field_simp
  linarith only [hi]

end Cells
end DelayedHopf
