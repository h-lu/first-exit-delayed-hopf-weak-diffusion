module

public import HopfSolutions.Proof.LateTrial

/-! A fixed summable majorant for the successive approximations all the way through the late region. -/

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


def Params.uniform (p : Params) (a : Data) (B : ℝ) :=
  max (Iteration.size a p.L*(mix a + 1)) (p.main a B*(budget a + profile a B))

lemma Params.uniform_pos (p : Params) (a : Data) (B : ℝ) : 0 < p.uniform a B :=
  lt_max_of_lt_left (mul_pos (Iteration.size_pos a p.hL) (add_pos (mix_pos a) zero_lt_one))

namespace Frame
variable (q : Frame a η B e χ h p U)
include q

lemma eta2 : η^2 ≤ Real.sqrt η := by
  rw [← s_eq q.he]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) ((s_small q.carriers.small).trans q.carriers.small.2)

lemma fixed_weight :
    Cells.Cover (E a η (p.r/2)) (32*totalMass^2) :=
  E_cover q.hn (half_pos p.hr).le

lemma upper : 0 ≤ p.uniform a B*Real.sqrt η :=
  mul_nonneg (p.uniform_pos a B).le (Real.sqrt_pos.mpr q.he).le

lemma domain : Iteration.Domain a η (slow a η B) (slow a η e) (-beta χ)
    (E a η (p.r/2)) (32*totalMass^2) (p.uniform a B*Real.sqrt η) :=
  ⟨q.he,q.roof.toApex,q.start,q.hβ,q.fixed_weight,by positivity,q.upper⟩

lemma total (hu : Invariant a η B e p U u) (ht : t ∈ region a η B e) (j : ℤ) :
    ‖scaled a η u t j‖ ≤ p.main a B*(budget a + profile a B)*E a η (p.b a η t) j := by
  have hm := p.main_pos a B
  have hs := (s_small q.carriers.small).trans q.carriers.small.2
  have hv := E_pos a η (p.b a η t) j
  have h₁ := (mul_le_of_le_one_left (low_pos a j).le hs).trans ((q.hw ht).bound j)
  have h₂ := mul_le_mul_of_nonneg_right (W_max q.ha ht) hv.le
  apply ((q.compare hu ht).all j).trans
  unfold profile
  linarith only [mul_le_mul_of_nonneg_left h₁ hm.le,mul_le_mul_of_nonneg_left h₂ hm.le]

lemma bounded (hu : Invariant a η B e p U u) :
    Iteration.Bound (slab a η B e) (E a η (p.r/2)) (p.uniform a B*Real.sqrt η) u := by
  intro z hz j
  rcases late_or_early q.he hz with hh|hh
  · have hv := hu.early.coarse q.ha q.past q.hs (Iteration.size_pos a p.hL).le _ hh j
    apply hv.trans
    exact mul_le_mul (mul_le_mul (le_max_left ..) q.eta2 (sq_nonneg _) (p.uniform_pos ..).le)
      (E_mono (half_le_self p.hr.le) ..) (E_pos ..).le q.upper
  have hv := q.total hu hh j
  have ht := (mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg η))
  rw [← Real.norm_of_nonneg (Real.sqrt_nonneg η),← Complex.norm_real,← norm_mul,
    scaled_mul q.he,section_time _ q.he,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg η),
    ← mul_assoc,mul_comm (Real.sqrt η)] at ht
  exact ht.trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.sqrt_nonneg _))
    (E_mono (q.hwidth hh).1 ..) (E_pos ..).le q.upper)

lemma approx_force (hu : Invariant a η B e p U u) (j : ℤ) :
    Approximable (slab a η B e) (Cells.forcing (-beta χ) u j) :=
  hu.reg.reaction (compact q.ha q.roof.toApex _) (fun _ hz => wedge_reflect hz)
    q.fixed_weight (q.bounded hu) q.upper _ _

end Frame

end Late
end DelayedHopf
