module

public import HopfSolutions.Proof.CrossingBound

/-! The damped cells gain a power of η with no loss of spatial width. -/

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


lemma exp_int {g : ℝ → ℂ} {l d A : ℝ} (hl : 0 ≤ l) (hd : 0 < d) (hA : 0 ≤ A)
    (hg : ∀ y ∈ Icc 0 l, ‖g y‖ ≤ A*Real.exp (-y/d)) :
    ‖∫ y in (0:ℝ)..l, g y‖ ≤ A*d := by
  have hh := exponential_length (z := 0) (α := 0) (f := fun z => A*Real.exp (z.re/d))
    hl hd hA (by fun_prop) (fun _ _ => by simp)
  simp only [Contour.length,back_re,Complex.zero_re,zero_sub] at hh
  exact (intervalIntegral.norm_integral_le_of_norm_le hl
    (Eventually.of_forall fun _ hy => hg _ ⟨hy.1.le,hy.2⟩)
    (Continuous.intervalIntegrable (by fun_prop) ..)).trans hh

namespace Frame
variable (q : Frame a η B e χ h p U)
include q

lemma damped (ht : t ∈ region a η B e) (hj : |index a η j| ≠ 1) {l : ℝ} (hl : 0 ≤ l) :
    ‖kernel a η j t (direction a η j) l‖ ≤ Real.exp (-l/(η/damping a)) :=
  damp q.ha q.he q.hn q.detune q.roof q.high (q.in_region ht) hj hl

lemma damped_int (ht : t ∈ region a η B e) (hj : |index a η j| ≠ 1)
    {A : ℝ} (hA : 0 ≤ A)
    (hc : ∀ y ∈ Icc 0 (t.re-cut a η),
      ‖react (scaled a η u) (back t (direction a η j) y) j‖ ≤ A) :
    ‖∫ y in (0:ℝ)..t.re-cut a η, integrand a η (-beta χ) u j t (direction a η j) y‖ ≤
      4*A*(η/damping a) := by
  refine exp_int (sub_nonneg.mpr ht.1) (div_pos q.he (damping_pos q.ha))
    (by positivity) (fun y hy => ?_)
  have hd := along_norm ((direction_le q.ha η j).trans q.ha.q_lt_one.le)
  rw [integrand,Cells.forcing,norm_mul,norm_mul,norm_mul]
  exact (mul_le_mul (mul_le_mul hd (q.damped ht hj hy.1) (norm_nonneg _) zero_le_two)
    (mul_le_mul q.hβ (hc y hy) (norm_nonneg _) zero_le_two) (by positivity)
    (by positivity)).trans_eq (by ring)

lemma damped_step (hu : Invariant a η B e p U u) (ht : t ∈ region a η B e)
    (hj : |index a η j| ≠ 1) {A : ℝ} (hA : 0 ≤ A)
    (hc : ∀ y ∈ Icc 0 (t.re-cut a η),
      ‖react (scaled a η u) (back t (direction a η j) y) j‖ ≤ A) :
    let l := t.re-cut a η
    let v := scaled a η (Iteration.response a η (-beta χ) u)
    ‖v t j‖ ≤ Real.exp (-l/(η/damping a))*‖v (back t (direction a η j) l) j‖ +
      4*A*(η/damping a) := by
  have hl : t.re-cut a η ∈ Icc 0 (t.re-cut a η) := ⟨sub_nonneg.mpr ht.1,le_rfl⟩
  dsimp only
  rw [duhamel q.ha q.he q.roof.toApex q.start q.positive (q.approx_force hu j)
    ht (direction_le q.ha η j) hl]
  apply (norm_add_le ..).trans
  rw [norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (q.damped ht hj hl.1) (norm_nonneg _))
    (q.damped_int ht hj hA hc)

lemma during {α y : ℝ} (hα : |α| ≤ a.q) (hy : 0 ≤ y) (t : ℂ) (j : ℤ) :
    W a (back t α y)*E a η (p.b a η (back t α y)) j ≤ W a t*E a η (p.b a η t) j :=
  mul_le_mul (W_back q.ha t hα hy) (E_back q.he p.hc hy ..)
    (E_pos ..).le (W_pos ..).le

lemma other_step (hu : Invariant a η B e p U u) (ht : t ∈ region a η B e)
    (hj : |index a η j| ≠ 1) :
    ‖difference a η U (Iteration.picard a η (-beta χ) u) t j‖ ≤
      p.R a B*η*s η*lowWeight a j +
      η*control a (p.R a B) t*W a t*E a η (p.b a η t) j := by
  let X := s η*lowWeight a j + W a t*E a η (p.b a η t) j
  have hx : 0 < X := add_pos (mul_pos (s_pos q.he) (low_pos ..)) (mul_pos (W_pos ..) (E_pos ..))
  have hh := p.cubic_pos a B
  have hf := p.entry_pos a B
  have he := q.he
  have hd := direction_le q.ha η j
  have hl : t.re-cut a η ∈ Icc 0 (t.re-cut a η) := ⟨sub_nonneg.mpr ht.1,le_rfl⟩
  have hb := back_region ht hd hl
  have hg := q.response hu hb (by rw [back_re]; ring) j
  have h₁ : s η^3 ≤ s η := pow_le_of_le_one (s_pos he).le
    ((s_small q.carriers.small).trans q.carriers.small.2) (by decide)
  rw [step_error he,patch_rest hj,sub_zero]
  refine (q.damped_step hu ht hj (mul_pos hh hx).le ?_).trans ?_
  · intro y hy
    apply ((q.thirds hu (back_region ht hd hy)).1 j).trans
    unfold X
    linarith only [mul_le_mul_of_nonneg_left (q.during hd hy.1 t j) hh.le,
      mul_le_mul_of_nonneg_left h₁ (mul_pos hh (low_pos a j)).le]
  have ht₁ : Real.exp (-(t.re-cut a η)/(η/damping a)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl.1)
      (div_pos he (damping_pos q.ha)).le)
  apply (add_le_add (mul_le_of_le_one_left (norm_nonneg _) ht₁) le_rfl).trans
  apply (add_le_add hg le_rfl).trans
  calc
    _ ≤ (p.entry a B + 4*p.cubic a B/damping a)*η*X := by
      have hv := mul_le_mul_of_nonneg_left (q.during hd hl.1 t j) (mul_pos hf he).le
      unfold X
      simp only [div_eq_mul_inv] at *
      linarith only [hv]
    _ ≤ p.R a B*η*X := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (p.room a B) he.le) hx.le
    _ ≤ _ := by
      unfold X
      linarith only [mul_le_mul_of_nonneg_right (min_control a (p.R_pos a B).le t)
        (mul_pos (mul_pos he (W_pos a t)) (E_pos a η (p.b a η t) j)).le]

end Frame

end Late
end DelayedHopf
