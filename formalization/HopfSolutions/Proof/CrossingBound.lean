module

public import HopfSolutions.Proof.LateBound
public import HopfSolutions.Proof.LateRemainder

/-! Seed error and nonlinear response on the common face of the two regions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Late


open Contour Cells DiskFlow
variable {a : Data} {η B e χ h : ℝ} {p : Params} {U : Pair}
  {u : Trace} {t : ℂ} {j : ℤ} {i : Side}

namespace Frame
variable (q : Frame a η B e χ h p U)
include q


lemma response (hu : Invariant a η B e p U u) (ht : t ∈ region a η B e)
    (hx : t.re = cut a η) (j : ℤ) :
    ‖scaled a η (Iteration.response a η (-beta χ) u) t j‖ ≤
      p.entry a B*η*(s η*lowWeight a j + W a t*E a η (p.b a η t) j) := by
  let z := Initial.sectionTime a η t
  have h₁ := q.in_region ht
  have hm := (Iteration.size_pos a p.hL).le
  have hi := hu.early.correct q.ha q.past q.hs hm (hu.reg.mono q.early_subset) q.hβ
    z (at_cut h₁ hx) j
  have hc := scale_upper q.ha q.base q.carriers.small q.roof q.tangent ht (q.norm t ht) h₁
  have hb := base_low q.ha j
  have he := q.he
  have hs := s_pos he
  have hh := Real.sqrt_pos.mpr he
  have hk := Iteration.error_pos a p.hL
  have hf : 0 < maxSize a B p.H := Real.exp_pos _
  have hr := E_pos a η p.r j
  have hw := W_pos a t
  have hl := low_pos a j
  have hv : Cells.envelope a η (slow a η B) p.r z j ≤
      (1+maxSize a B p.H)*Real.sqrt η*(s η*lowWeight a j + W a t*E a η p.r j) := by
    rw [envelope_eq,P]
    unfold z
    apply (add_le_add (mul_le_mul_of_nonneg_left hb (sq_nonneg η))
      (mul_le_mul_of_nonneg_right hc hr.le)).trans
    rw [← s_eq he]
    linarith only [show 0 ≤ maxSize a B p.H * Real.sqrt η * s η * lowWeight a j by positivity,
      show 0 ≤ Real.sqrt η * W a t * E a η p.r j by positivity]
  have hb' : p.b a η t = p.r := by simp [Params.b,width,hx]
  rw [hb',scaled,norm_div,Complex.norm_real,Real.norm_of_nonneg hh.le,div_le_iff₀ hh]
  exact hi.trans ((mul_le_mul_of_nonneg_left hv (mul_pos hk he).le).trans_eq
    (by unfold Params.entry; ring))

lemma first_bound (hu : Invariant a η B e p U u) (ht : t ∈ region a η B e)
    (hx : t.re = cut a η) (hj : |index a η j| = 1) :
    ‖difference a η U (Iteration.picard a η (-beta χ) u) t j‖ ≤
      p.coupled a B*η*(W a t*E a η (p.b a η t) j) := by
  have hn : index a η j ≠ 0 := by intro hh; simp [hh] at hj
  have he := q.he
  have hm := p.entry_pos a B
  have hw := W_pos a t
  have hu' := q.response hu ht hx j
  have hh := (mul_le_of_le_one_left (low_pos a j).le
    ((s_small q.carriers.small).trans q.carriers.small.2)).trans (q.low ht hn)
  have hf := first_correction q.ha q.carriers.small hx.le
  have hk := patchCost_pos p.hr p.hC
  have hp := q.carriers.patch_bound (ht.2.1.trans q.last.le) (q.inside ht) j
  rw [step_error he]
  apply (norm_sub_le ..).trans
  apply (add_le_add hu' hp).trans
  unfold Params.coupled
  linarith only [mul_le_mul_of_nonneg_left hh (mul_pos hm he).le,
    mul_le_mul_of_nonneg_left hf (mul_pos (mul_pos hk hw) (E_pos a η (p.b a η t) j)).le]

end Frame

end Late
end DelayedHopf
