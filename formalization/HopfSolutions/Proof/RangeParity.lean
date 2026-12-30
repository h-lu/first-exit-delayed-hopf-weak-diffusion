module

public import HopfSolutions.Proof.RangeSolution

/-! Uniform control of high even harmonics with the cubic coefficient retained. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Late.Wide

open Contour Cells DiskFlow
variable {a : Data} {η B e χ h : ℝ} {p : Params} {U : Pair}
  {u : Trace} {t : ℂ} {j : ℤ} {i : Side}


namespace Params
variable (p : Params) (a : Data) (B : ℝ)
def far := p.D*(budget a+embed (2*p.r)*profile a B)
def change := p.R a B*budget a+largest a B (p.R a B)*profile a B
def firstGrade := max (p.uniform a B) (p.far a B+p.change a B)
def initialError := p.entry a B*(budget a+minSize a B p.H)
def improved (x : ℝ) := p.initialError a B+4*(1+p.P)*cubeMass x/damping a
def secondGrade := max (p.uniform a B) (p.far a B+p.improved a B (p.firstGrade a B))
def even := p.improved a B (p.secondGrade a B)

lemma far_pos : 0 < p.far a B :=
  mul_pos p.hD (add_pos (budget_pos a) (mul_pos (embed_pos (mul_pos zero_lt_two p.hr))
    (profile_pos ..)))
lemma largest_pos : 0 < largest a B (p.R a B) := mul_pos (p.R_pos ..) (Real.exp_pos _)
lemma change_pos : 0 < p.change a B :=
  add_pos (mul_pos (p.R_pos ..) (budget_pos _)) (mul_pos (p.largest_pos a B) (profile_pos ..))
lemma firstGrade_pos : 0 < p.firstGrade a B := lt_max_of_lt_left (p.uniform_pos ..)
lemma secondGrade_pos : 0 < p.secondGrade a B := lt_max_of_lt_left (p.uniform_pos ..)
lemma initialError_pos : 0 < p.initialError a B :=
  mul_pos (p.entry_pos ..) (add_pos (budget_pos _) (Real.exp_pos _))
lemma improved_pos (ha : a.Valid) {x : ℝ} (hx : 0 < x) : 0 < p.improved a B x :=
  add_pos (p.initialError_pos ..) (div_pos (mul_pos (by have := p.hP; positivity) (cubeMass_pos hx)) (damping_pos ha))
lemma even_pos (ha : a.Valid) : 0 < p.even a B := p.improved_pos a B ha (p.secondGrade_pos a B)
end Params

namespace Solution
variable (q : Solution a η B e χ h p U u)
include q

lemma far_linear (ht : t ∈ region a η B e) (hj : |index a η j| ≠ 1) :
    ‖scaled a η (Initial.exactMode a η) t j‖ ≤
      p.far a B*s η*E a η (p.b a η t) j := by
  have hs := s_pos q.he
  have hw := W_pos a t
  have hv := E_pos a η (p.b a η t) j
  have hd := p.hD
  have hl := scaled_low q.he q.linear ht j
  have hh := q.linear.high _ _ ht j
  have hd' := (q.strong.at_most q.carriers.small (by omega : 2 ≤ order a+4)).trans
    (eta_s q.carriers.small)
  have he := embed_pos (mul_pos zero_lt_two p.hr)
  have hb := (leak_peak q.hn p.hr (q.inside ht)
    (show 4*p.r ≤ 8*p.r by linarith [p.hr]) hj).trans
    (mul_le_mul_of_nonneg_right hd' (mul_pos he hv).le)
  have hx : ‖Initial.beamTrace a η t j / (Real.sqrt η:ℂ)‖ ≤
      p.D*W a t*(s η*(embed (2*p.r)*E a η (p.b a η t) j)) := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
      div_le_iff₀ (Real.sqrt_pos.mpr q.he)]
    exact hh.trans ((mul_le_mul_of_nonneg_left hb
      (mul_pos (mul_pos hd (Real.sqrt_pos.mpr q.he)) hw).le).trans_eq (by ring))
  have h₁ := norm_add_le_of_le hl hx
  rw [sub_add_cancel] at h₁
  apply h₁.trans
  unfold Params.far profile
  linarith only [mul_le_mul_of_nonneg_left ((q.hw ht).bound j) (mul_pos hd hs).le,
    mul_le_mul_of_nonneg_left (W_max q.ha ht) (mul_pos (mul_pos (mul_pos hd hs) he) hv).le]

lemma difference_bound (ht : t ∈ region a η B e) (j : ℤ) :
    ‖difference a η U u t j‖ ≤ p.change a B*η*E a η (p.b a η t) j := by
  have hs := (mul_le_of_le_one_left (low_pos a j).le
    ((s_small q.carriers.small).trans q.carriers.small.2)).trans ((q.hw ht).bound j)
  have hh := mul_le_mul (control_le q.ha (p.R_pos a B).le ht) (W_max q.ha ht)
    (W_pos ..).le (p.largest_pos ..).le
  apply (q.late t ht j).trans
  unfold Params.change profile
  linarith only [mul_le_mul_of_nonneg_left hs (mul_pos (p.R_pos a B) q.he).le,
    mul_le_mul_of_nonneg_left hh (mul_pos q.he (E_pos a η (p.b a η t) j)).le]

lemma other (ht : t ∈ region a η B e) (hj : |index a η j| ≠ 1) :
    ‖scaled a η u t j‖ ≤ (p.far a B+p.change a B)*η*E a η (p.b a η t) j := by
  have hh := q.difference_bound ht j
  rw [difference,patch_add q.he,patch_rest hj,add_zero] at hh
  have hh' := norm_add_le_of_le hh (q.far_linear ht hj)
  rw [sub_add_cancel] at hh'
  apply hh'.trans
  linarith only [mul_le_mul_of_nonneg_left (s_small q.carriers.small)
    (mul_pos (p.far_pos a B) (E_pos a η (p.b a η t) j)).le]

lemma fixed_bound (ht : t ∈ region a η B e) (j : ℤ) :
    ‖scaled a η u t j‖ ≤ p.uniform a B*E a η (p.r/2) j := by
  apply (q.total q.toInvariant ht j).trans
  exact mul_le_mul (le_max_right ..) (E_mono (q.hwidth ht).1 ..) (E_pos ..).le (p.uniform_pos ..).le

lemma first_grade (ht : t ∈ region a η B e) :
    Grade a η (p.r/2) η 1 (p.firstGrade a B) (scaled a η u t) := by
  refine ⟨p.firstGrade_pos ..,fun j => (q.fixed_bound ht j).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) (E_pos ..).le),fun j hj => ?_⟩
  have hv : Even (index a η j) := by rw [Int.even_iff]; omega
  apply (q.other ht (small_even hv)).trans
  exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right ..) q.he.le)
    (E_mono (q.hwidth ht).1 ..) (E_pos ..).le (mul_pos (p.firstGrade_pos ..) q.he).le

end Solution

namespace Solution
variable (q : Solution a η B e χ h p U u)
include q


lemma cut_bound (ht : t ∈ region a η B e) (hx : t.re = cut a η) :
    W a t ≤ minSize a B p.H*s η := by
  have hv := q.past.left _ (at_cut (q.in_region ht) hx)
  have hk : 0 < minSize a B p.H := Real.exp_pos _
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr q.he)
  rw [mul_left_comm, s_eq q.he]
  exact (scale_lower q.ha q.he q.roof q.tangent t).trans
    (mul_le_mul_of_nonneg_left hv hk.le)

lemma initial_error (ht : t ∈ region a η B e) (hx : t.re = cut a η) {b : ℝ}
    (hb : b ≤ p.r/2) (j : ℤ) :
    ‖scaled a η (Iteration.response a η (-beta χ) u) t j‖ ≤
      p.initialError a B*η*s η*E a η b j := by
  have hv := E_pos a η (p.b a η t) j
  have he := q.he
  have hn := p.entry_pos a B
  have hs := s_pos he
  have hu := q.response q.toInvariant ht hx j
  apply hu.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (E_mono (hb.trans (q.hwidth ht).1) a η j)
    (mul_pos (mul_pos (p.initialError_pos a B) he) hs).le)
  have h₁ := mul_le_mul_of_nonneg_left ((q.hw ht).bound j) hs.le
  have h₂ := mul_le_mul_of_nonneg_right (q.cut_bound ht hx) hv.le
  unfold Params.initialError
  linarith only [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (mul_pos hn he).le]

lemma improve {r d x : ℝ} (hr : r ∈ Ioc 0 (p.r/2)) (hd : s η ≤ d)
    (hs : Real.exp (-(r/8)*(N a η:ℝ)) ≤ d)
    (hu : ∀ z ∈ region a η B e, Grade a η r d 1 x (scaled a η u z))
    (ht : t ∈ region a η B e) (hj : Even (index a η j)) :
    ‖scaled a η (Iteration.response a η (-beta χ) u) t j‖ ≤
      p.improved a B x*η*d*E a η (r/4) j := by
  have hx := (hu _ ht).pos
  have hc := cubeMass_pos hx
  have he := q.he
  have hv := E_pos a η (r/4) j
  have hd' := (s_pos he).trans_le hd
  have ha := direction_le q.ha η j
  have hl : t.re-cut a η ∈ Icc 0 (t.re-cut a η) := ⟨sub_nonneg.mpr ht.1,le_rfl⟩
  have h₁ := q.initial_error (back_region ht ha hl) (by rw [back_re]; ring)
    (show r/4 ≤ p.r/2 by linarith [hr.1,hr.2]) j
  have h₂ : Real.exp (-(t.re-cut a η)/(η/damping a)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl.1)
      (div_pos he (damping_pos q.ha)).le)
  apply (q.damped_step q.toInvariant ht (small_even hj)
    (mul_pos (mul_pos hc hd') hv).le ?_).trans
  · apply (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) h₂).trans h₁) le_rfl).trans
    unfold Params.improved
    simp only [div_eq_mul_inv] at hv ⊢
    linarith only [mul_le_mul_of_nonneg_left hd (mul_pos (mul_pos (p.initialError_pos a B) he) hv).le]
  intro y hy
  have hw := back_region ht ha hy
  exact Grade.cube (hu _ hw) (hu _ (region_conj hw)) q.hn hr.1 hs hj

lemma second_grade (hs : strong a η (p.r/64)) (ht : t ∈ region a η B e) :
    Grade a η (p.r/8) (s η) 1 (p.secondGrade a B) (scaled a η u t) := by
  have hr := p.hr
  refine ⟨p.secondGrade_pos ..,fun j => (q.fixed_bound ht j).trans
    (mul_le_mul (le_max_left ..) (E_mono (by linarith) ..) (E_pos ..).le
      (p.secondGrade_pos ..).le),fun j hj => ?_⟩
  have hv : Even (index a η j) := by rw [Int.even_iff]; omega
  have hi := q.improve (r := p.r/2) ⟨by positivity,le_rfl⟩ (s_small q.carriers.small)
    (slip q.hn q.carriers.small hs (by linarith) (s_small q.carriers.small))
    (fun _ => q.first_grade) ht hv
  rw [show p.r/2/4 = p.r/8 by ring] at hi
  have hg := p.improved_pos a B q.ha (p.firstGrade_pos a B)
  have he := eta_s q.carriers.small
  have hl := q.far_linear ht (small_even hv)
  have hp := mul_le_mul_of_nonneg_left (E_mono
    (show p.r/8 ≤ p.b a η t by linarith [(q.hwidth ht).1]) a η j)
    (mul_pos (p.far_pos a B) (s_pos q.he)).le
  rw [q.rest ht (small_even hv)]
  apply (norm_add_le_of_le (hl.trans hp) hi).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _ : _ ≤ p.secondGrade a B)
      (s_pos q.he).le) (E_pos ..).le)
  linarith only [mul_le_mul_of_nonneg_left he (mul_pos hg (E_pos a η (p.r/8) j)).le]

lemma even_response (hs : strong a η (p.r/64)) (ht : t ∈ region a η B e)
    (hj : Even (index a η j)) :
    ‖scaled a η (Iteration.response a η (-beta χ) u) t j‖ ≤
      p.even a B*η*s η*E a η (p.r/32) j := by
  have hr := p.hr
  have hi := q.improve (r := p.r/8) ⟨by positivity,by linarith⟩ le_rfl
    (slip q.hn q.carriers.small hs (by linarith) le_rfl) (fun _ => q.second_grade hs) ht hj
  rwa [show p.r/8/4 = p.r/32 by ring] at hi

lemma even_error (hs : strong a η (p.r/64)) (ht : t ∈ region a η B e)
    (hj : Even (index a η j)) :
    ‖u (Initial.sectionTime a η t) j - Initial.linearTrace a η t j‖ ≤
      p.even a B*η^3*E a η (p.r/32) j := by
  rw [← scaled_mul q.he a u t j,q.rest ht (small_even hj),mul_add,scaled_mul q.he]
  change ‖_ + _ - Initial.exactMode a η (Initial.sectionTime a η t) j‖ ≤ _
  rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg η)]
  apply (mul_le_mul_of_nonneg_left (q.even_response hs ht hj) (Real.sqrt_nonneg _)).trans_eq
  rw [pow_succ η 2,← s_eq q.he]
  ring

end Solution

end Late.Wide
end DelayedHopf
