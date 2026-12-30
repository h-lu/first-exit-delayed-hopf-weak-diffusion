module

public import HopfSolutions.Proof.FiberCover
public import HopfSolutions.Proof.EntryLinear

/-! Convolution estimates for the fixed source and the moving carrier lattice. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Cells


variable {a : Data} {η r : ℝ}

def E (a : Data) (η r : ℝ) (j : ℤ) := Real.exp (-r*depth a η j)*bare a η j

lemma E_pos (a : Data) (η r : ℝ) (j : ℤ) : 0 < E a η r j :=
  mul_pos (Real.exp_pos _) (bare_pos ..)

lemma E_mono {s : ℝ} (hr : r ≤ s) (a : Data) (η : ℝ) (j : ℤ) :
    E a η s j ≤ E a η r j := by
  unfold E
  have := bare_pos a η j
  have := depth_nonneg a η j
  gcongr

lemma E_at {m : ℤ} (hm : m ∈ offsets a η) (r : ℝ) (n : ℤ) :
    E a η r (n*N a η+m) = Real.exp (-r*|(m:ℝ)|) / (1+|(n:ℝ)|+|(m:ℝ)|)^4 := by
  rw [E,depth_at hm,bare,radius_at hm,← div_eq_mul_one_div]

lemma E_le (hr : 0 ≤ r) (a : Data) (η : ℝ) (j : ℤ) :
    E a η r j ≤ bare a η j :=
  mul_le_of_le_one_left (bare_pos ..).le (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (depth_nonneg ..)))

lemma E_cover (hn : 0 < N a η) (hr : 0 ≤ r) :
    Cover (E a η r) (32 * totalMass^2) := by
  refine from_product (bare_sum hn) (fun j => (bare_pos a η j).le)
    (mul_le_mul_of_nonneg_left (bare_mass hn) (by norm_num)) (E_pos a η r)
    (fun j => by rw [E,E,depth_neg hn,bare,radius_neg hn]; rfl) (E_le hr a η) ?_
  intro i j
  have h₁ := prod_le (radius_pos a η i) (radius_pos a η j) (radius_pos a η (i+j))
    (radius_add hn i j) (by decide : 4 ≤ 4)
  have h₂ : Real.exp (-r*depth a η i)*Real.exp (-r*depth a η j) ≤
      Real.exp (-r*depth a η (i+j)) := by
    rw [← Real.exp_add,← mul_add]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (depth_add hn i j) (neg_nonpos.mpr hr))
  rw [E,E,E,mul_mul_mul_comm]
  apply (mul_le_mul h₂ h₁ (mul_nonneg (bare_pos ..).le (bare_pos ..).le)
    (Real.exp_pos _).le).trans_eq
  unfold bare
  ring

def sourceBare (j : ℤ) := 1/(1+|(j:ℝ)|)^3
lemma sourceBare_pos (j : ℤ) : 0 < sourceBare j := by unfold sourceBare; positivity

lemma source_cover (ha : a.Valid) :
    Cover (Contour.base a) (32 * totalMass) := by
  have h (j : ℤ) : sourceBare j ≤ sqTail j := by
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg (j:ℝ))) (by decide : 2 ≤ 3))
  have hs : Summable sourceBare :=
    sqTail_sum.of_nonneg_of_le (fun j => (sourceBare_pos j).le) h
  have hc (j : ℤ) : Contour.base a j = Real.exp (-a.σ*|(j:ℝ)|)*sourceBare j :=
    div_eq_mul_one_div _ _
  have hp (j : ℤ) : Contour.base a j ≤ sourceBare j := by
    rw [hc]
    exact mul_le_of_le_one_left (sourceBare_pos _).le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.σ_pos.le) (abs_nonneg _)))
  refine from_product hs (fun j => (sourceBare_pos j).le)
    (mul_le_mul_of_nonneg_left (hs.tsum_le_tsum h sqTail_sum) (by norm_num))
    (Contour.base_pos a) (fun j => by simp [Contour.base]) hp ?_
  intro i j
  have hi : 1+|((i+j:ℤ):ℝ)| ≤ (1+|(i:ℝ)|)+(1+|(j:ℝ)|) := by
    rw [Int.cast_add]
    linarith [abs_add_le (i:ℝ) (j:ℝ)]
  have h₁ := prod_le (by positivity) (by positivity) (by positivity) hi (by decide : 3 ≤ 4)
  have h₂ : Real.exp (-a.σ*|(i:ℝ)|)*Real.exp (-a.σ*|(j:ℝ)|) ≤
      Real.exp (-a.σ*|((i+j:ℤ):ℝ)|) := by
    rw [← Real.exp_add,← mul_add,Int.cast_add]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (abs_add_le ..) (neg_nonpos.mpr ha.σ_pos.le))
  rw [hc,hc,hc,mul_mul_mul_comm]
  apply (mul_le_mul h₂ h₁ (by positivity) (Real.exp_pos _).le).trans_eq
  unfold sourceBare
  ring

end Cells
end DelayedHopf
