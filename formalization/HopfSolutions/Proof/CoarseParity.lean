module

public import HopfSolutions.Proof.CellParity

/-! The first parity estimate and the improved gate size after carrier normalization. -/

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


namespace Params
variable (p : Params) (a : Data) (B : ℝ)
def far := p.D*(budget a+embed (2*p.r)*profile a B)
def change := p.R a B*budget a+largest a B (p.R a B)*profile a B
def firstGrade := max (p.uniform a B) (p.far a B+p.change a B)
def initialError := p.entry a B*(budget a+minSize a B p.H)
def improved (x : ℝ) := p.initialError a B+4*cubeMass x/damping a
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
  add_pos (p.initialError_pos ..) (div_pos (mul_pos (by norm_num) (cubeMass_pos hx)) (damping_pos ha))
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

end Late
end DelayedHopf
