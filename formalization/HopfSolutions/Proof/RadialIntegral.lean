module

public import HopfSolutions.Proof.RadialDistance

/-! A bounded primitive controlling both the integrable errors and the passage beyond the pole abscissa. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Radial

open Passage Tracks Scaled Modal
open DelayedHopf.Growth hiding amp

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ R₀ x y w s u L M D : ℝ}
variable {t z c : ℂ} {Z : ℝ → ℂ} {f g h : ℝ → ℝ} {F : Frame} {I : Set ℝ}

def sumWeight (η r : ℝ) := r ^ (1/4:ℝ) + Real.sqrt (η/r)
def primitive (η r : ℝ) := -4*r^(1/4:ℝ) + 2*Real.sqrt (η/r) - 5
def potential (η : ℝ) (c z : ℂ) := speed c z * primitive η ‖z‖

lemma terms (h : Range η r) :
    r^(1/4:ℝ) ∈ Icc (0:ℝ) 1 ∧ Real.sqrt (η/r) ∈ Icc (0:ℝ) 1 := by
  have hp := h.rp
  exact ⟨⟨by positivity,Real.rpow_le_one hp.le h.cap (by norm_num)⟩,Real.sqrt_nonneg _,
    by simpa using Real.sqrt_le_sqrt ((div_le_one hp).mpr h.small)⟩

lemma basic (h : Range η r) :
    sumWeight η r ∈ Icc (0:ℝ) 2 ∧ primitive η r ∈ Icc (-9:ℝ) (-3) := by
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := terms h
  unfold sumWeight primitive
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

lemma bounded (hc : ‖c‖ ≤ 2) (h : Range η ‖z‖) : |potential η c z| ≤ 18 := by
  have ht := (basic h).2
  rw [potential,abs_mul]
  exact (mul_le_mul ((speed_le ..).trans hc) (abs_le.mpr
    ⟨ht.1,ht.2.trans (by norm_num : (-3:ℝ) ≤ 9)⟩) (abs_nonneg _) zero_le_two).trans_eq
    (by norm_num)

lemma root_D (h : Range η (f s)) (hd : HasDerivAt f x s) :
    HasDerivAt (fun y => Real.sqrt (η/f y))
      (-(x * Real.sqrt (η/f s)/(2*f s))) s := by
  have hp := div_pos h.ep h.rp
  have hh := ((hasDerivAt_const s η).fun_div hd h.rp.ne').sqrt hp.ne'
  have hr := h.rp
  have ht := Real.sqrt_pos.mpr hp
  convert hh using 1
  field_simp
  rw [Real.sq_sqrt hp.le]
  field_simp
  ring

lemma primitive_D (h : Range η (f s)) (hd : HasDerivAt f x s) :
    HasDerivAt (fun y => primitive η (f y)) (-(x*sumWeight η (f s)/f s)) s := by
  have ht := (hd.rpow_const (p := 1/4) (Or.inl h.rp.ne')).const_mul (-4)
  have hh := (ht.add ((root_D h hd).const_mul 2)).sub_const 5
  convert hh using 1
  · rfl
  rw [Real.rpow_sub_one h.rp.ne',sumWeight]
  ring


lemma potential_D (hd : HasDerivAt Z (-c) s) (hc : 1 ≤ ‖c‖) (h : Range η ‖Z s‖) :
    ∃ A, HasDerivAt (fun y => potential η c (Z y)) A s ∧
      (sumWeight η ‖Z s‖ + bend c (Z s))/‖Z s‖ ≤ A := by
  have ht := (speed_D hd h.rp).mul (primitive_D h (norm_D hd h.rp))
  refine ⟨_,ht,?_⟩
  have hh := basic h
  have hb := bend_nn c (Z s)
  have hv := mul_le_mul_of_nonneg_left
    (show 1+sumWeight η ‖Z s‖ ≤ -primitive η ‖Z s‖ by linarith [hh.1.2,hh.2.2]) hb
  have hs := le_mul_of_one_le_left hh.1.1 (one_le_pow₀ hc (n := 2))
  have hr := h.rp
  field_simp
  unfold bend at hv ⊢
  linarith only [hv,hs]

lemma bend_one (hz : 0 < ‖z‖) :
    bend 1 z = z.im^2/‖z‖^2 := by
  rw [bend,speed,one_mul,Complex.conj_re,norm_one,one_pow,div_pow]
  rw [sub_eq_iff_eq_add,← add_div,Complex.sq_norm,Complex.normSq_apply]
  have hh : 0 < z.re*z.re+z.im*z.im := by
    rw [← Complex.normSq_apply,← Complex.sq_norm]; exact sq_pos_of_pos hz
  rw [eq_div_iff hh.ne']
  ring

lemma bend_lower (ha : a.Valid) (hz : 0 < ‖z‖) (hn : 0 ≤ (a.Λ*z).re) (hr : z.re ≤ 0) :
    a.p^2 / 2 ≤ bend 1 z := by
  rw [Passage.projected] at hn
  have ht : a.p^2*z.re^2 ≤ z.im^2 := by
    have hh := pow_le_pow_left₀ (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
      ha.p_pos.le hr)) (show -(a.p*z.re) ≤ z.im by linarith) 2
    simpa only [neg_sq,mul_pow] using hh
  rw [bend_one hz,div_le_div_iff₀ zero_lt_two (sq_pos_of_pos hz),
    Complex.sq_norm,Complex.normSq_apply]
  linarith only [ht,mul_le_of_le_one_left (sq_nonneg z.im)
    (pow_le_one₀ ha.p_pos.le ha.p_lt_one.le (n := 2))]

lemma ray_le (ha : a.Valid) (hz : 0 < ‖z‖) (hn : 0 ≤ (a.Λ*z).re) :
    rayRate z ≤ speed 1 z / ‖z‖ + (4/a.p^2) * (bend 1 z/‖z‖) := by
  have hp := ha.p_pos
  have hb := bend_nn 1 z
  have hh : 0 ≤ 4/a.p^2 * (bend 1 z/‖z‖) := by positivity
  rw [rayRate,speed_div]
  refine max_le (le_add_of_nonneg_right hh) ?_
  by_cases ht : 0 ≤ z.re
  · have hs : 0 ≤ speed 1 z := by rw [speed,one_mul,Complex.conj_re]; positivity
    have hu := div_nonneg hs hz.le
    exact (max_le (by linarith : -(speed 1 z/‖z‖)/3 ≤ 0) le_rfl).trans (add_nonneg hu hh)
  have hv := bend_lower ha hz hn (le_of_not_ge ht)
  have hs := (neg_le_abs (speed 1 z)).trans (speed_le ..)
  rw [norm_one] at hs
  have hu : 2 ≤ 4/a.p^2 * bend 1 z := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hp)]
    linarith only [hv]
  rw [← mul_div_assoc]
  have hv' := div_le_div_of_nonneg_right hu hz.le
  have hs' := div_le_div_of_nonneg_right hs hz.le
  rw [neg_div] at hs'
  rw [show 2/‖z‖ = 2*(1/‖z‖) by ring] at hv'
  apply max_le <;> linarith only [hv',hs',show 0 < 1/‖z‖ by positivity]
end Radial
end DelayedHopf
