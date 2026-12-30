module

public import HopfSolutions.Proof.CellSums

/-! Comparison with the linear section, including offsets beyond the balanced cell. -/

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


def sectionTrace (a : Data) (η : ℝ) (u : Trace) : Trace := u ∘ Initial.sectionTime a η

def Params.distance (p : Params) (a : Data) (B : ℝ) :=
  max (p.C*profile a B) (max (p.change a B) (p.even a B))

lemma Params.distance_pos (p : Params) (a : Data) (B : ℝ) : 0 < p.distance a B :=
  lt_max_of_lt_left (mul_pos p.hC (profile_pos ..))

namespace Solution
variable (q : Solution a η B e χ h p U u) {r : ℝ}
include q

lemma fixed_change (ht : t ∈ region a η B e) (hr : r ≤ p.r/32) (j : ℤ) :
    ‖difference a η U u t j‖ ≤ p.distance a B*η*E a η r j := by
  have h₁ : p.change a B ≤ p.distance a B := (le_max_left ..).trans (le_max_right ..)
  exact (q.difference_bound ht j).trans
    (mul_le_mul (mul_le_mul_of_nonneg_right h₁ q.he.le)
      (E_mono (by linarith [p.hr,(q.hwidth ht).1]) ..)
      (E_pos ..).le (mul_pos (p.distance_pos ..) q.he).le)

lemma fixed_even (hs : strong a η (p.r/64)) (ht : t ∈ region a η B e)
    (hr : r ≤ p.r/32) (hj : Even (index a η j)) :
    ‖sectionTrace a η u t j - Initial.linearTrace a η t j‖ ≤
      p.distance a B*η^3*E a η r j := by
  have h₁ : p.even a B ≤ p.distance a B := (le_max_right ..).trans (le_max_right ..)
  exact (q.even_error hs ht hj).trans
    (mul_le_mul (mul_le_mul_of_nonneg_right h₁ (pow_pos q.he 3).le)
      (E_mono hr ..) (E_pos ..).le (mul_pos (p.distance_pos ..) (pow_pos q.he 3)).le)

lemma fixed_odd (ht : t ∈ region a η B e) (hr : r ≤ p.r/32) (hj : |index a η j| ≠ 1) :
    ‖sectionTrace a η u t j - Initial.linearTrace a η t j‖ ≤
      p.distance a B*η*Real.sqrt η*E a η r j := by
  have hh := q.fixed_change ht hr j
  rw [difference,patch_add q.he,patch_rest hj,add_zero,scaled,scaled,← sub_div,norm_div,
    Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_le_iff₀ (Real.sqrt_pos.mpr q.he)] at hh
  rwa [mul_right_comm (p.distance a B*η)]

lemma central (hs : strong a η (p.r/64)) (ht : t ∈ region a η B e)
    (hr : r ≤ p.r/32) (m : ℤ) :
    ‖(band a η (sectionTrace a η u) t 0 m/(η:ℂ)^2 + Initial.low a m) -
      (band a η (Initial.linearTrace a η) t 0 m/(η:ℂ)^2 + Initial.low a m)‖ ≤
      p.distance a B*η*Initial.decay r m := by
  have he := q.he
  have hd := p.distance_pos a B
  have hm := Initial.decay_pos r m
  rw [add_sub_add_right_eq_sub,← sub_div,band,band]
  split_ifs with h
  · rw [norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg he.le,div_le_iff₀ (pow_pos he 2)]
    exact (q.fixed_even hs ht hr (j := 0*N a η+m)
      (by rw [index_at h]; exact ⟨0,by norm_num⟩)).trans
      ((mul_le_mul_of_nonneg_left (E_single h 0 r) (by positivity :
        0 ≤ p.distance a B*η^3)).trans_eq (by ring))
  rw [sub_self,zero_div,norm_zero]
  positivity

lemma incident (ht : t ∈ region a η B e) (hr : r ≤ p.r/32) (i : Side) (m : ℤ) :
    ‖(band a η (sectionTrace a η u) t i.sign m/(Real.sqrt η:ℂ) - fourierCoeff (U i t) m) -
      (band a η (Initial.linearTrace a η) t i.sign m/(Real.sqrt η:ℂ) -
        fourierCoeff (Initial.free a η i t) m)‖ ≤ p.distance a B*η*Initial.decay r m := by
  have hh := q.he
  have hd := p.distance_pos a B
  rw [band,band]
  split_ifs with hm
  · let j := i.sign*N a η+m
    have hi : index a η j = i.sign := index_at hm _
    have h := q.fixed_change ht hr j
    rw [difference,patch_add hh,patch_main hi,show off a η j = m from off_at hm _,
      correction_eq,mode] at h
    apply le_trans _ (mul_le_mul_of_nonneg_left (E_single hm i.sign r) (mul_pos hd hh).le)
    convert h using 2
    unfold sectionTrace Initial.linearTrace scaled j
    simp only [Function.comp_apply]
    ring
  rw [Initial.free_coeff,ite_eq_right hm,zero_div,zero_sub,sub_zero,sub_zero,norm_neg]
  have hr' := p.hr
  have hw := W_pos a t
  have he : Initial.decay (8*p.r) m ≤ η*Initial.decay r m := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (q.strong.one q.carriers.small)
      (Initial.decay_pos ..).le)
    rw [Initial.decay,Initial.decay,← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (away q.hn hm) hr'.le,
      mul_le_mul_of_nonneg_right hr (abs_nonneg (m:ℝ)),mul_nonneg hr'.le (abs_nonneg (m:ℝ))]
  have h₁ := (mul_le_mul_of_nonneg_left (W_max q.ha ht) p.hC.le).trans
    (show p.C*profile a B ≤ p.distance a B from le_max_left ..)
  exact (q.carriers.bound t (ht.2.1.trans q.last.le) i m).1.trans
    ((mul_le_mul h₁ he (Initial.decay_pos ..).le hd.le).trans_eq (by ring))

end Solution

end Late
end DelayedHopf
