module

public import HopfSolutions.Proof.DampedStep

/-! Weighted horizontal integration in the two carrier cells. -/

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


lemma horizontal_sum (ht : t ∈ region a η B e) (hj : |index a η j| = 1)
    {l : ℝ} (hl : l ∈ Icc 0 (t.re-cut a η)) :
    ‖kernel a η j t 0 l‖ * (W a (back t 0 l)*E a η (p.b a η (back t 0 l)) j) ≤
      Real.exp 1 * (W a t*E a η (p.b a η t) j) :=
  horizontal q.ha q.he p.hc q.shrink ht hl (q.slope j hj _ (q.norm t ht))

lemma weighted_integral (hu : Invariant a η B e p U u) (ht : t ∈ region a η B e)
    (hi : index a η j = i.sign) :
    ‖∫ y in (0:ℝ)..t.re-cut a η, kernel a η j t 0 y *
       remainder a η χ U u i j (back t 0 y)‖ ≤
      η*control a (p.R a B) t*W a t*E a η (p.b a η t) j / 2 := by
  let w := W a t*E a η (p.b a η t) j
  let A := Real.exp 1*p.remCost a B*η*w
  let R := p.R a B
  have hR := p.R_pos a B
  have hr := rate_pos q.ha
  have he := q.he
  have hw : 0 < w := mul_pos (W_pos ..) (E_pos ..)
  have hk := p.rem_pos a B q.ha q.base
  have h₀ : |(0:ℝ)| ≤ a.q := by simpa using (q_pos q.ha).le
  have hj : |index a η j| = 1 := hi ▸ sign_abs i
  have hh : Continuous (fun y => A * (control a R (back t 0 y)*pace a (back t 0 y))) := by
    unfold control pace back
    fun_prop
  have hl := sub_nonneg.mpr ht.1
  refine (intervalIntegral.norm_integral_le_of_norm_le hl
    (Eventually.of_forall fun y hy => ?_) (hh.intervalIntegrable ..)).trans ?_
  · have hy' : y ∈ Icc 0 (t.re-cut a η) := ⟨hy.1.le,hy.2⟩
    have h₁ := q.rem_bound hu (back_region ht h₀ hy') hi
    have h₂ := q.horizontal_sum ht hj hy'
    have h₃ := mul_le_mul_of_nonneg_left h₂
      (mul_pos hk (mul_pos (mul_pos he (control_pos a hR (back t 0 y))) (pace_pos a (back t 0 y)))).le
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)).trans
    unfold delta A w R
    linarith only [h₃]
  rw [intervalIntegral.integral_const_mul]
  have hA : 0 < A := by unfold A; positivity
  apply (mul_le_mul_of_nonneg_left (integral_control q.ha hR t _) hA.le).trans
  rw [← mul_div_assoc,div_le_iff₀ (mul_pos hR hr)]
  have h₁ := (div_le_iff₀ hr).mp (p.last a B)
  have h₂ := mul_le_mul_of_nonneg_right h₁ (mul_pos (mul_pos he (control_pos a hR t)) hw).le
  unfold A w at *
  linarith only [h₂]

lemma carrier_step (hu : Invariant a η B e p U u) (ht : t ∈ region a η B e)
    (hj : |index a η j| = 1) :
    ‖difference a η U (Iteration.picard a η (-beta χ) u) t j‖ ≤
      η*control a (p.R a B) t*W a t*E a η (p.b a η t) j := by
  obtain ⟨i,hi⟩ := sign_exists hj
  have h₀ : |(0:ℝ)| ≤ a.q := by simpa using (q_pos q.ha).le
  have hl : t.re-cut a η ∈ Icc 0 (t.re-cut a η) := ⟨sub_nonneg.mpr ht.1,le_rfl⟩
  have hb := back_region ht h₀ hl
  have hg := q.first_bound hu hb (by rw [back_re]; ring) hj
  rw [evolution q.ha q.roof.toApex q.start q.positive q.carriers (q.approx_force hu j)
    ht (ht.2.1.trans_lt q.last) hi hl]
  apply (norm_add_le ..).trans
  rw [norm_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_left hg (norm_nonneg _))
    (q.weighted_integral hu ht hi)).trans
  have h₁ := mul_le_mul_of_nonneg_left (q.horizontal_sum ht hj hl)
    (mul_pos (p.coupled_pos a B) q.he).le
  have h₂ := mul_le_mul_of_nonneg_right ((p.first a B).trans (min_control a (p.R_pos a B).le t))
    (mul_pos (mul_pos q.he (W_pos a t)) (E_pos a η (p.b a η t) j)).le
  linarith only [h₁,h₂]

lemma invariant (hu : Invariant a η B e p U u) :
    Invariant a η B e p U (Iteration.picard a η (-beta χ) u) := by
  refine ⟨hu.reg.picard q.ha q.roof.toApex q.start q.fixed_weight (q.bounded hu) q.upper _ _,
    q.past.enclose q.ha q.hs hu.early (hu.reg.mono q.early_subset) q.hβ q.price,?_⟩
  intro t ht j
  rcases eq_or_ne |index a η j| 1 with hj | hj
  · exact le_add_of_nonneg_of_le (mul_nonneg (mul_nonneg (mul_pos (p.R_pos a B) q.he).le
      (s_pos q.he).le) (low_pos ..).le) (q.carrier_step hu ht hj)
  exact q.other_step hu ht hj

end Frame

end Late
end DelayedHopf
