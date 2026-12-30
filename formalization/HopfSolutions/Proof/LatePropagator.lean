module

public import HopfSolutions.Proof.BandGenerator

/-! Horizontal and tilted propagators on the carrier scale. The zero cell uses the prescribed tilt q. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Late


open Contour Initial Cells
variable {a : Data} {η B e α l c : ℝ} {t : ℂ} {j : ℤ}

def kernel (a : Data) (η : ℝ) (j : ℤ) (t : ℂ) (α l : ℝ) :=
  K a η j (sectionTime a η t) (sectionTime a η (back t α l))

def damping (a : Data) := min (lowRate a) (a.p/4)
def direction (a : Data) (η : ℝ) (j : ℤ) :=
  if index a η j = 0 then a.q else 0

lemma damping_pos (ha : a.Valid) : 0 < damping a :=
  lt_min (lowRate_pos ha) (by have := ha.p_pos; positivity)

lemma direction_le (ha : a.Valid) (η : ℝ) (j : ℤ) : |direction a η j| ≤ a.q := by
  unfold direction
  split
  · rw [abs_of_pos (q_pos ha)]
  · simpa using (q_pos ha).le

lemma prop_le (ha : a.Valid) (he : 0 < η) (t : ℂ) (hα : |α| ≤ a.q) (l : ℝ) (j : ℤ) :
    ‖kernel a η j t α l‖ ≤ Real.exp
      ((U a (omega a η j) (sectionTime a η t)-α*V (omega a η j) (sectionTime a η t))*l/η) := by
  rw [kernel,section_back,K_norm ha,weight,Real.exp_le_exp,G,G,Ut,Vt,eps]
  have hi := hα.trans ha.q_lt_one.le
  have hh : 0 ≤ 1-α^2 := by nlinarith [abs_nonneg α,sq_abs α]
  field_simp
  linarith only [mul_nonneg hh (sq_nonneg (η^3*l))]

lemma above (ha : a.Valid) (B : ℝ) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), slow a η B-a.p ≤ a.p/4 := by
  have h : Tendsto (fun η => slow a η B - a.p) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa [slow] using ((tendsto_s₀ a).add ((eta_tendsto.pow 3).mul_const B)).sub_const a.p
  exact h.eventually (ge_mem_nhds (by have := ha.p_pos; positivity))

lemma damp_rate (ha : a.Valid) (hn : 0 < N a η) (hh : normal a η)
    (hb : Opening a η (slow a η B)) (hs : slow a η B-a.p ≤ a.p/4)
    (hz : sectionTime a η t ∈ slab a η B e) (hj : |index a η j| ≠ 1) :
    U a (omega a η j) (sectionTime a η t) -
      direction a η j*V (omega a η j) (sectionTime a η t) ≤ -damping a := by
  have hx := (wedge_time ha hb.toApex hz).2
  unfold direction
  split_ifs with h
  · apply le_trans _ (neg_le_neg (min_le_left (lowRate a) _))
    have hp := hb.small
    unfold lowRate at hp ⊢
    unfold U V
    linarith only [hp,mul_le_mul_of_nonneg_left ((le_abs_self _).trans hz.2.2)
      (q_pos ha).le,mul_nonneg (q_margin ha).le (sub_nonneg.mpr hx),
      mul_le_mul_of_nonneg_left (central ha hn hh h) (sub_nonneg.mpr ha.p_lt_q.le)]
  apply le_trans _ (neg_le_neg (min_le_right _ (a.p/4)))
  rw [zero_mul,sub_zero,U]
  have h₂ : 2 ≤ |index a η j| := by
    have hp : 0 < |index a η j| := abs_pos.mpr h
    omega
  linarith only [hx,hs,mul_le_mul_of_nonneg_left (outer ha hn hh h₂) ha.p_pos.le]

lemma damp (ha : a.Valid) (he : 0 < η) (hn : 0 < N a η) (hh : normal a η)
    (hb : Opening a η (slow a η B)) (hs : slow a η B-a.p ≤ a.p/4)
    (hz : sectionTime a η t ∈ slab a η B e) (hj : |index a η j| ≠ 1) (hl : 0 ≤ l) :
    ‖kernel a η j t (direction a η j) l‖ ≤ Real.exp (-l/(η/damping a)) := by
  apply (prop_le ha he t (direction_le ha η j) l j).trans
  rw [Real.exp_le_exp,div_div_eq_mul_div,neg_mul,mul_comm l,← neg_mul]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (damp_rate ha hn hh hb hs hz hj) hl) he.le

end Late
end DelayedHopf
